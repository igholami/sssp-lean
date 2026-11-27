import SSSP.Primitives.StoredClusterRows

/-! Select eligible cluster IDs by actual Boolean scans and an implemented
word-key minimum. No existence witness is selected to produce an identifier. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def collectClusterCandidates {k : ℕ} (test : Fin k → Comp Bool) :
    List (Fin k) → Comp (List (Fin k))
  | [] => Comp.pure []
  | v::rest => Comp.bind (test v) fun eligible =>
    Comp.bind (Comp.emit .branch eligible) fun take =>
    Comp.bind (collectClusterCandidates test rest) fun tail =>
      if take then Comp.emit .arrayWrite (v::tail) else Comp.pure tail

theorem collectClusterCandidates_val {k : ℕ} (test : Fin k → Comp Bool) (todo : List (Fin k)) :
    (collectClusterCandidates test todo).val=todo.filter (fun v => (test v).val) := by
  induction todo with
  | nil => rfl
  | cons v rest ih =>
    simp only [collectClusterCandidates,Comp.bind_val',Comp.emit_val,ih,List.filter_cons]
    cases (test v).val <;> rfl

theorem collectClusterCandidates_cost {k : ℕ} (test : Fin k → Comp Bool)
    (bound : ℕ) (hbound : ∀v,(test v).cost≤bound) (todo : List (Fin k)) :
    (collectClusterCandidates test todo).cost≤(bound+2)*todo.length := by
  induction todo with
  | nil => rfl
  | cons v rest ih =>
    have ht := hbound v
    simp only [collectClusterCandidates,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases (test v).val <;> simp [Comp.pure_cost,Comp.emit_cost,List.length_cons] <;> nlinarith

noncomputable def selectClusterMinimum {k : ℕ} (test : Fin k → Comp Bool)
    (key : Fin k → ℕ) (anchor : Fin k) : Comp (Option (Fin k)) :=
  Comp.bind (collectClusterCandidates test (List.finRange k)) fun candidates =>
  Comp.bind (buildDepthMinima (fun _ => anchor) key candidates) fun cache =>
    Comp.emit .arrayRead (cache anchor)

theorem selectClusterMinimum_val {k : ℕ} (test : Fin k → Comp Bool)
    (key : Fin k → ℕ) (anchor : Fin k) :
    (selectClusterMinimum test key anchor).val=
      minimumDepth key ((List.finRange k).filter (fun v => (test v).val)) := by
  simp only [selectClusterMinimum,Comp.bind_val',Comp.emit_val,buildDepthMinima_val,
    collectClusterCandidates_val]
  simp

theorem selectClusterMinimum_spec {k : ℕ} (test : Fin k → Comp Bool)
    (key : Fin k → ℕ) (anchor selected : Fin k)
    (hselected : (selectClusterMinimum test key anchor).val=some selected) :
    (test selected).val=true ∧ ∀v,(test v).val=true → key selected≤key v := by
  rw [selectClusterMinimum_val] at hselected
  have hs := minimumDepth_spec key _ selected hselected
  simp only [List.mem_filter,List.mem_finRange,true_and] at hs
  exact hs

theorem selectClusterMinimum_none {k : ℕ} (test : Fin k → Comp Bool)
    (key : Fin k → ℕ) (anchor : Fin k) :
    (selectClusterMinimum test key anchor).val=none ↔ ∀v,(test v).val≠true := by
  rw [selectClusterMinimum_val,minimumDepth_none]
  constructor
  · intro he v hv
    have hm : v∈(List.finRange k).filter (fun v => (test v).val) := by simp [hv]
    rw [he] at hm
    cases hm
  · intro hn
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    exact hn v (List.mem_filter.mp hv).2

theorem selectClusterMinimum_cost {k : ℕ} (test : Fin k → Comp Bool)
    (key : Fin k → ℕ) (anchor : Fin k) (bound : ℕ) (hbound : ∀v,(test v).cost≤bound) :
    (selectClusterMinimum test key anchor).cost≤(bound+10)*k+1 := by
  let candidates := collectClusterCandidates test (List.finRange k)
  have hc := collectClusterCandidates_cost test bound hbound (List.finRange k)
  have ht := buildDepthMinima_cost (fun _ => anchor) key candidates.val
  have hl : candidates.val.length≤k := by
    rw [collectClusterCandidates_val]
    exact (List.length_filter_le _ _).trans (by simp)
  simp only [List.length_finRange] at hc
  simp only [selectClusterMinimum,Comp.bind_cost',Comp.emit_cost]
  change candidates.cost+(buildDepthMinima (fun _ => anchor) key candidates.val).cost+1≤_
  nlinarith

namespace StoredClusterRows
variable {n : ℕ} (data : StoredClusterRows n)

noncomputable def selectParent (cardinality : Fin data.size → ℕ) (u : Fin data.size) :
    Comp (Option (Fin data.size)) :=
  selectClusterMinimum (data.testProperSubset u) cardinality u

theorem selectParent_spec (cardinality : Fin data.size → ℕ) (u p : Fin data.size)
    (hp : (data.selectParent cardinality u).val=some p) :
    data.memberSet u⊂data.memberSet p ∧
      ∀v,data.memberSet u⊂data.memberSet v → cardinality p≤cardinality v := by
  have hs := selectClusterMinimum_spec (data.testProperSubset u) cardinality u p hp
  simpa only [data.testProperSubset_correct] using hs

theorem selectParent_none (cardinality : Fin data.size → ℕ) (u : Fin data.size) :
    (data.selectParent cardinality u).val=none ↔ ∀v,¬data.memberSet u⊂data.memberSet v := by
  exact (selectClusterMinimum_none (data.testProperSubset u) cardinality u).trans (by
    simp only [ne_eq,data.testProperSubset_correct])

theorem selectParent_cost (cardinality : Fin data.size → ℕ) (u : Fin data.size) :
    (data.selectParent cardinality u).cost≤(14*n+12)*data.size+1 :=
  selectClusterMinimum_cost (data.testProperSubset u) cardinality u (14*n+2)
    (fun v => le_of_eq (data.testProperSubset_cost u v))

noncomputable def buildDescendingCardinalities (cardinality : Fin data.size → ℕ) :
    Comp (Fin data.size → ℕ) :=
  buildDependentTable fun u => Comp.bind (Comp.emit .arrayRead (cardinality u)) fun count =>
    Comp.emit .wordSub (n-count)

@[simp] theorem buildDescendingCardinalities_val (cardinality : Fin data.size → ℕ)
    (u : Fin data.size) :
    (data.buildDescendingCardinalities cardinality).val u=n-cardinality u :=
  buildDependentTable_val _ _

@[simp] theorem buildDescendingCardinalities_cost (cardinality : Fin data.size → ℕ) :
    (data.buildDescendingCardinalities cardinality).cost=4*data.size := by
  rw [buildDescendingCardinalities,buildDependentTable_cost]
  simp only [Comp.bind_cost',Comp.emit_cost,List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul]
  omega

noncomputable def selectRootOption (descending : Fin data.size → ℕ) (u : Fin data.size) :
    Comp (Option (Fin data.size)) :=
  selectClusterMinimum (data.testSubset u) descending u

theorem selectRootOption_ne_none (descending : Fin data.size → ℕ) (u : Fin data.size) :
    (data.selectRootOption descending u).val≠none := by
  intro hn
  have h := (selectClusterMinimum_none (data.testSubset u) descending u).mp hn u
  exact h ((data.testSubset_correct u u).mpr (Finset.Subset.refl _))

noncomputable def selectRoot (descending : Fin data.size → ℕ) (u : Fin data.size) :
    Comp (Fin data.size) :=
  let selected := data.selectRootOption descending u
  let branch := Comp.emit .branch selected.val
  {val := selected.val.get (Option.isSome_iff_ne_none.mpr (data.selectRootOption_ne_none descending u))
   trace := selected.trace++branch.trace}

theorem selectRoot_selected (descending : Fin data.size → ℕ) (u : Fin data.size) :
    (data.selectRootOption descending u).val=some (data.selectRoot descending u).val := by
  simp only [selectRoot]
  exact (Option.some_get _).symm

theorem selectRoot_spec (cardinality : Fin data.size → ℕ)
    (hsize : ∀v,cardinality v=(data.memberSet v).card)
    (u : Fin data.size) :
    data.memberSet u⊆data.memberSet ((data.selectRoot (fun v => n-cardinality v) u).val) ∧
      ∀v,data.memberSet u⊆data.memberSet v →
        cardinality v≤cardinality ((data.selectRoot (fun v => n-cardinality v) u).val) := by
  have hs := selectClusterMinimum_spec (data.testSubset u) (fun v => n-cardinality v) u
    (data.selectRoot (fun v => n-cardinality v) u).val (data.selectRoot_selected _ u)
  refine ⟨(data.testSubset_correct _ _).mp hs.1,?_⟩
  intro v hv
  have hh := hs.2 v ((data.testSubset_correct _ _).mpr hv)
  have hvn : cardinality v≤n := by
    rw [hsize]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (data.memberSet v)
  have hrn : cardinality (data.selectRoot (fun v => n-cardinality v) u).val≤n := by
    rw [hsize]
    simpa only [Fintype.card_fin] using Finset.card_le_univ
      (data.memberSet (data.selectRoot (fun v => n-cardinality v) u).val)
  omega

theorem selectRoot_cost (descending : Fin data.size → ℕ) (u : Fin data.size) :
    (data.selectRoot descending u).cost≤(7*n+10)*data.size+2 := by
  have hs := selectClusterMinimum_cost (data.testSubset u) descending u (7*n)
    (fun v => le_of_eq (data.testSubset_cost u v))
  unfold selectRoot
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change (data.selectRootOption descending u).cost+1≤_
  change (data.selectRootOption descending u).cost≤(7*n+10)*data.size+1 at hs
  omega

end StoredClusterRows
end SSSP.Primitives
