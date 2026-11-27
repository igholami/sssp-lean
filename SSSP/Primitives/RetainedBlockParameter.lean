import SSSP.Primitives.RetainedFloorLogConstruction
import SSSP.Primitives.TreeQueriesCore

/-! Read the retained floor-log entry and compute the tree micro-block width
with an actual shift, comparison, branch, and returned word copy. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def buildRetainedBlockParameter {capacity length : ℕ}
    {live : List (ScalarSpan capacity)} (nodes : ℕ)
    (logs : RetainedScalarArray capacity ℕ length) (owned : ScalarArrayOwnership live logs)
    (correct : ∀i : Fin length,logs.cells[i.val]'(by rw [logs.size_eq];exact i.isLt)=Nat.log 2 i.val)
    (inside : nodes+1<length) : Comp {width : ℕ // width=blockParam nodes} :=by
  let index:=Comp.wordAdd nodes 1
  let loaded:=readRetainedScalar logs owned ⟨index.val,inside⟩
  let shifted:=Comp.wordShiftRight loaded.val 3
  let small:=Comp.wordLt shifted.val 2
  let selected:=Comp.branchValue small.val
  let copied:=if selected.val then Comp.wordAdd 2 0 else Comp.wordAdd shifted.val 0
  have returned : copied.val=blockParam nodes :=by
    have logEq : loaded.val=Nat.log 2 (nodes+1) :=by
      rw [readRetainedScalar_val,correct]
      rfl
    have quotient : shifted.val=Nat.log 2 (nodes+1)/8 :=by
      simp only [shifted,Comp.wordShiftRight,Comp.emit_val,Nat.shiftRight_eq_div_pow,logEq]
    simp only [copied,Comp.wordAdd_val,selected,Comp.branchValue_val,small,Comp.wordLt_val,quotient,Nat.add_zero]
    unfold blockParam
    by_cases narrow : Nat.log 2 (nodes+1)/8<2
    · simp only [narrow,decide_true,ite_true,Comp.wordAdd_val,Nat.add_zero,max_eq_left (by omega : Nat.log 2 (nodes+1)/8≤2)]
    · simp only [narrow,decide_false,Bool.false_eq_true,ite_false,Comp.wordAdd_val,Nat.add_zero,max_eq_right (by omega : 2≤Nat.log 2 (nodes+1)/8)]
  exact ⟨⟨copied.val,returned⟩,index.trace++loaded.trace++shifted.trace++small.trace++selected.trace++copied.trace⟩

theorem buildRetainedBlockParameter_cost {capacity length : ℕ}
    {live : List (ScalarSpan capacity)} (nodes : ℕ)
    (logs : RetainedScalarArray capacity ℕ length) (owned : ScalarArrayOwnership live logs)
    (correct : ∀i : Fin length,logs.cells[i.val]'(by rw [logs.size_eq];exact i.isLt)=Nat.log 2 i.val)
    (inside : nodes+1<length) : (buildRetainedBlockParameter nodes logs owned correct inside).cost=9 :=by
  unfold buildRetainedBlockParameter Comp.cost
  simp only [List.length_append]
  split_ifs <;> rfl
end SSSP.Primitives
