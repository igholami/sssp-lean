import SSSP.Primitives.DependentTableValues
import SSSP.Primitives.ComponentDepthMinimum
import Mathlib.Data.Finset.Card

/-! Explicit dense Boolean cluster rows. Subset tests and cardinalities are
computed by scans of the stored rows, using word operations only. The finite
sets below describe the arrays in proofs and are not queried by the programs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure StoredClusterRows (n : ℕ) where
  rows : Array (Array Bool)
  width : ∀i : Fin rows.size, rows[i].size=n

namespace StoredClusterRows
variable {n : ℕ} (data : StoredClusterRows n)

abbrev size : ℕ := data.rows.size

def member (row : Fin data.size) (v : Fin n) : Bool :=
  (data.rows[row.val]'row.isLt)[v.val]'(Nat.lt_of_lt_of_eq v.isLt (data.width row).symm)

noncomputable def memberSet (row : Fin data.size) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => data.member row v=true

@[simp] theorem mem_memberSet (row : Fin data.size) (v : Fin n) :
    v∈data.memberSet row ↔ data.member row v=true := by
  classical
  simp [memberSet]

def readMember (row : Fin data.size) (v : Fin n) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (⟨data.rows[row.val]'row.isLt,data.width row⟩ : {values : Array Bool //values.size=n})) fun values =>
    Comp.emit .arrayRead (values.val[v.val]'(by rw [values.property];exact v.isLt))

@[simp] theorem readMember_val (row : Fin data.size) (v : Fin n) :
    (data.readMember row v).val=data.member row v := rfl
@[simp] theorem readMember_cost (row : Fin data.size) (v : Fin n) :
    (data.readMember row v).cost=2 := rfl

def scanSubset (left right : Fin data.size) : List (Fin n) → Comp Bool
  | [] => Comp.pure true
  | v::rest =>
    Comp.bind (data.readMember left v) fun a =>
    Comp.bind (data.readMember right v) fun b =>
    Comp.bind (Comp.emit .wordBit (!a)) fun absent =>
    Comp.bind (Comp.emit .wordBit (absent||b)) fun included =>
    Comp.bind (scanSubset left right rest) fun tail =>
      Comp.emit .wordBit (included&&tail)

theorem scanSubset_true (left right : Fin data.size) (vertices : List (Fin n)) :
    (data.scanSubset left right vertices).val=true ↔
      ∀v∈vertices,data.member left v=true → data.member right v=true := by
  induction vertices with
  | nil => simp [scanSubset,Comp.pure_val]
  | cons v rest ih =>
    simp only [scanSubset,Comp.bind_val',Comp.emit_val,readMember_val,Bool.and_eq_true,ih]
    cases ha : data.member left v <;> cases hb : data.member right v <;>
      simp [ha,hb,List.mem_cons,forall_eq_or_imp]

@[simp] theorem scanSubset_cost (left right : Fin data.size) (vertices : List (Fin n)) :
    (data.scanSubset left right vertices).cost=7*vertices.length := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    simp only [scanSubset,Comp.bind_cost',readMember_cost,Comp.emit_cost,ih,List.length_cons]
    omega

def testSubset (left right : Fin data.size) : Comp Bool :=
  data.scanSubset left right (List.finRange n)

theorem testSubset_correct (left right : Fin data.size) :
    (data.testSubset left right).val=true ↔ data.memberSet left⊆data.memberSet right := by
  rw [testSubset,scanSubset_true]
  simp only [List.mem_finRange,true_implies]
  constructor
  · intro h v hv;exact (data.mem_memberSet right v).mpr (h v ((data.mem_memberSet left v).mp hv))
  · intro h v hv;exact (data.mem_memberSet right v).mp (h ((data.mem_memberSet left v).mpr hv))

@[simp] theorem testSubset_cost (left right : Fin data.size) :
    (data.testSubset left right).cost=7*n := by simp [testSubset]

def testProperSubset (left right : Fin data.size) : Comp Bool :=
  Comp.bind (data.testSubset left right) fun forward =>
  Comp.bind (data.testSubset right left) fun backward =>
  Comp.bind (Comp.emit .wordBit (!backward)) fun strict =>
    Comp.emit .wordBit (forward&&strict)

theorem testProperSubset_correct (left right : Fin data.size) :
    (data.testProperSubset left right).val=true ↔ data.memberSet left⊂data.memberSet right := by
  classical
  have hnot (flag : Bool) : (!flag)=true ↔ ¬flag=true := by cases flag <;> decide
  simp only [testProperSubset,Comp.bind_val',Comp.emit_val,Bool.and_eq_true,hnot,data.testSubset_correct]
  constructor
  · rintro ⟨hsub,hn⟩
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hn he.symm.subset⟩
  · intro h
    exact ⟨h.1,fun hr => (Finset.ssubset_iff_subset_ne.mp h).2 (Finset.Subset.antisymm h.1 hr)⟩

@[simp] theorem testProperSubset_cost (left right : Fin data.size) :
    (data.testProperSubset left right).cost=14*n+2 := by
  simp only [testProperSubset,Comp.bind_cost',testSubset_cost,Comp.emit_cost]
  omega

def scanCardinality (row : Fin data.size) : List (Fin n) → Comp ℕ
  | [] => Comp.pure 0
  | v::rest =>
    Comp.bind (data.readMember row v) fun present =>
    Comp.bind (scanCardinality row rest) fun count =>
    Comp.bind (Comp.emit .branch present) fun take =>
      if take then Comp.emit .wordAdd (count+1) else Comp.pure count

theorem scanCardinality_val (row : Fin data.size) (vertices : List (Fin n)) :
    (data.scanCardinality row vertices).val=(vertices.filter (data.member row)).length := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    simp only [scanCardinality,Comp.bind_val',readMember_val,Comp.emit_val,ih,List.filter_cons]
    cases data.member row v <;> simp [Comp.pure_val,Comp.emit_val,List.length_cons,Nat.add_comm]

theorem scanCardinality_cost (row : Fin data.size) (vertices : List (Fin n)) :
    (data.scanCardinality row vertices).cost≤4*vertices.length := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    simp only [scanCardinality,Comp.bind_cost',readMember_cost,Comp.emit_cost,Comp.emit_val]
    split_ifs <;> simp only [Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

noncomputable def buildCardinalities : Comp (Fin data.size → ℕ) :=
  buildDependentTable fun row => data.scanCardinality row (List.finRange n)

theorem buildCardinalities_correct (row : Fin data.size) :
    (data.buildCardinalities).val row=(data.memberSet row).card := by
  classical
  rw [buildCardinalities,buildDependentTable_val,scanCardinality_val]
  have hnd := (List.nodup_finRange n).filter (data.member row)
  rw [←List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp [memberSet]

theorem buildCardinalities_cost : data.buildCardinalities.cost≤(4*n+2)*data.size := by
  rw [buildCardinalities,buildDependentTable_cost]
  have h : ∀todo : List (Fin data.size),
      (todo.map (fun row => (data.scanCardinality row (List.finRange n)).cost)).sum≤4*n*todo.length := by
    intro todo
    induction todo with
    | nil => simp
    | cons row rest ih =>
      have hc := data.scanCardinality_cost row (List.finRange n)
      simp only [List.length_finRange] at hc
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have hh := h (List.finRange data.size)
  simp only [List.length_finRange] at hh
  nlinarith

end StoredClusterRows
end SSSP.Primitives
