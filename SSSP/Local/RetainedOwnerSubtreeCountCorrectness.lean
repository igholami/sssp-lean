import SSSP.Local.RetainedOwnerSubtreeCounts
import SSSP.Local.RetainedOwnerSubtreeCountResetSemantics
import SSSP.Local.RetainedOwnerSubtreeCountRunCorrectness

/-! The two executed passes compute the actual subtree cardinalities of the
input mark column. All cell-value preconditions are discharged by the reset. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem buildSubtreeCounts_correct (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) :
    (∀u,(buildSubtreeCounts input initial).val.markedValue u=initial.markedValue u) ∧
      ∀u,(buildSubtreeCounts input initial).val.pendingValue u=
        markedSubtreeCount (rootedOfTree T root) initial.markedValue u :=by
  let reset:=(resetSubtreeCounts input 0 G.n (by rw [input.graph.nWord_eq]) initial).val
  have resetSpec:=resetSubtreeCounts_spec input 0 G.n (by rw [input.graph.nWord_eq]) initial
  have invariant : CountInvariant input reset initial.markedValue (fun _=>0) :=by
    constructor
    · intro u
      have h:=congrArg (fun table : RetainedScalarArray capacity Bool G.n=>
        table.cells[u.val]'(by rw [table.size_eq];exact u.isLt)) resetSpec.1
      exact h
    · intro u
      change reset.pendingValue u=(if initial.markedValue u then 1 else 0)+
        (((rootedOfTree T root).children u).map fun _=>0).sum
      change (resetSubtreeCounts input 0 G.n _ initial).val.pendingValue u=_
      rw [resetSpec.2 u]
      simp only [u.isLt,↓reduceIte,Nat.zero_add,List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.add_zero]
  have unvisited : ∀u∈input.order.cells.toList.take G.n,(fun _ : Fin G.n=>0) u=0 :=by
    intro u member
    rfl
  have completed : ∀u,u∉input.order.cells.toList.take G.n →
      (fun _ : Fin G.n=>0) u=markedSubtreeCount (rootedOfTree T root) initial.markedValue u :=by
    intro u absent
    have member : u∈input.order.cells.toList:=input.order_perm.mem_iff.mpr (List.mem_finRange u)
    have full : input.order.cells.toList.take G.n=input.order.cells.toList:=List.take_of_length_le (by
      simp only [Array.length_toList,input.order.size_eq];exact le_rfl)
    apply False.elim
    apply absent
    rw [full]
    exact member
  have accumulated:=runSubtreeCounts_correct input initial.markedValue G.n (by rw [input.graph.nWord_eq])
    reset (fun _=>0) invariant unvisited completed
  unfold buildSubtreeCounts
  simp only [Comp.bindCertified_val,ReadonlyGraphInput.readNodeCount_val,Comp.bind_val',Comp.invoke_val,
    Comp.emit_val,Nat.zero_add]
  exact accumulated

 theorem buildSubtreeCounts_word_bound (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (v : Fin G.n) :
    (buildSubtreeCounts input initial).val.pendingValue v≤ input.graph.nWord :=by
  rw [(buildSubtreeCounts_correct input initial).2 v]
  have h:=markedSubtreeCount_le (rootedOfTree T root) initial.markedValue v
  rw [input.graph.nWord_eq]
  exact h

end SSSP.Local.RetainedOwnerResidual
