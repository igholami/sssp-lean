import SSSP.Primitives.MedianPruningRun
import SSSP.Primitives.IntegerRealPowerScaling
import SSSP.Primitives.DependentTable

/-! Alignment is tested by N^10*s≥σ via actual binary shift/add scaling.
Median pruning uses logarithmically many expensive tests in each name group. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def testIntegerAlignment (N : ℕ) (key scale : ℝ) : Comp Bool :=
  Comp.bind (scaleRealByNatPower N 10 scale) fun scaled =>Comp.realLe key scaled

@[simp] theorem testIntegerAlignment_val (N : ℕ) (key scale : ℝ) :
    (testIntegerAlignment N key scale).val=decide (key≤(N : ℝ)^10*scale) := by
  simp only [testIntegerAlignment,Comp.bind_val',scaleRealByNatPower_val,Comp.realLe,Comp.emit_val]

theorem testIntegerAlignment_cost (N : ℕ) (key scale : ℝ) :
    (testIntegerAlignment N key scale).cost≤100*(Nat.log 2 N+1)+73 := by
  have h:=scaleRealByNatPower_cost N 10 scale
  simp only [testIntegerAlignment,Comp.bind_cost',Comp.realLe_cost]
  omega

noncomputable def classifyAlignmentGroup {b : ℕ} (N : ℕ) (key : ℝ)
    (records : List (MedianRecord b)) : Comp (List (Fin b×Bool)) :=
  runMedianPruning (testIntegerAlignment N key) records

theorem classifyAlignmentGroup_cost {b : ℕ} (N : ℕ) (key : ℝ)
    (records : List (MedianRecord b)) :
    (classifyAlignmentGroup N key records).cost≤1110*records.length+
      (Nat.log 2 records.length+1)*(100*(Nat.log 2 N+1)+73)+6 :=
  runMedianPruning_cost (testIntegerAlignment N key) _ (testIntegerAlignment_cost N key) records

theorem classifyAlignmentGroup_correct {b : ℕ} (N : ℕ) (key : ℝ)
    (records : List (MedianRecord b)) :
    let output:=(classifyAlignmentGroup N key records).val
    (output.map Prod.fst).Perm (records.map Prod.snd) ∧
    (∀r∈records,(r.2,decide (key≤(N : ℝ)^10*r.1))∈output) ∧
    (∀id flag,(id,flag)∈output →∃r∈records,r.2=id ∧flag=decide (key≤(N : ℝ)^10*r.1)) := by
  apply runMedianPruning_correct (testIntegerAlignment N key) (fun scale =>key≤(N : ℝ)^10*scale)
    (testIntegerAlignment_val N key)
  intro x y hxy hx
  exact hx.trans (mul_le_mul_of_nonneg_left hxy (by positivity))

noncomputable def readAlignmentGroup {b k : ℕ} (N : ℕ) (keys : Fin k →ℝ)
    (groups : Fin k →List (MedianRecord b)) (name : Fin k) :
    Comp {flags : List (Fin b×Bool) //
      (flags.map Prod.fst).Perm ((groups name).map Prod.snd) ∧
      (∀r∈groups name,(r.2,decide (keys name≤(N : ℝ)^10*r.1))∈flags) ∧
      (∀id flag,(id,flag)∈flags →∃r∈groups name,r.2=id ∧flag=decide (keys name≤(N : ℝ)^10*r.1))} := by
  let key:=Comp.emit .arrayRead (keys name)
  let records:=Comp.emit .arrayRead (groups name)
  let run:=classifyAlignmentGroup N key.val records.val
  exact {
    val := ⟨run.val,classifyAlignmentGroup_correct N key.val records.val⟩
    trace := key.trace++records.trace++run.trace }

theorem readAlignmentGroup_cost {b k : ℕ} (N : ℕ) (keys : Fin k →ℝ)
    (groups : Fin k →List (MedianRecord b)) (name : Fin k) :
    (readAlignmentGroup N keys groups name).cost≤1110*(groups name).length+
      (Nat.log 2 (groups name).length+1)*(100*(Nat.log 2 N+1)+73)+8 := by
  have h:=classifyAlignmentGroup_cost N (keys name) (groups name)
  unfold readAlignmentGroup
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+1+(classifyAlignmentGroup N (keys name) (groups name)).cost≤_
  omega

noncomputable def buildGroupedAlignment {b k : ℕ} (N : ℕ) (keys : Fin k →ℝ)
    (groups : Fin k →List (MedianRecord b)) :=buildDependentTable (readAlignmentGroup N keys groups)

end SSSP.Local
