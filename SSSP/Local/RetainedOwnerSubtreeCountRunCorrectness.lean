import SSSP.Local.RetainedOwnerSubtreeCountInvariant
import SSSP.Local.RetainedOwnerSubtreeCountRun

/-! Postorder correctness of the physical A₀ count accumulation. The returned
map below is an erased induction witness, never an executable table callback. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem runSubtreeCounts_correct (input : RetainedMSTSelectionInput G T root capacity live)
    (marks : Fin G.n→Bool) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : State input) (returned : Fin G.n→ℕ),
    CountInvariant input state marks returned →
    (∀u∈input.order.cells.toList.take remaining,returned u=0) →
    (∀u,u∉input.order.cells.toList.take remaining → returned u=markedSubtreeCount (rootedOfTree T root) marks u) →
    (∀u,(runSubtreeCounts input remaining bound state).val.markedValue u=marks u) ∧
      ∀u,(runSubtreeCounts input remaining bound state).val.pendingValue u=
        markedSubtreeCount (rootedOfTree T root) marks u :=by
  have orderLength : input.order.cells.toList.length=G.n :=by
    simp only [Array.length_toList,input.order.size_eq]
  have orderNodup : input.order.cells.toList.Nodup:=input.order_perm.symm.nodup (List.nodup_finRange _)
  intro remaining
  induction remaining with
  | zero=>
      intro bound state returned invariant unvisited complete
      rw [runSubtreeCounts]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
      constructor
      · exact invariant.1
      · intro u
        have all : returned=markedSubtreeCount (rootedOfTree T root) marks :=by
          funext v
          exact complete v (by simp)
        rw [invariant.2 u,all]
        exact (markedSubtreeCount_eq (rootedOfTree T root) marks u).symm
  | succ remaining ih=>
      intro bound state returned invariant unvisited complete
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      have listBound : remaining < input.order.cells.toList.length :=by omega
      let node : Fin G.n:=input.order.cells.toList[remaining]'listBound
      have zero : returned node=0 :=by
        apply unvisited
        exact List.mem_take_iff_getElem.mpr ⟨remaining,by omega,rfl⟩
      have childComplete : ∀c∈(rootedOfTree T root).children node,
          returned c=markedSubtreeCount (rootedOfTree T root) marks c :=by
        intro c member
        apply complete
        intro before
        obtain ⟨i,hi,same⟩:=List.mem_take_iff_getElem.mp before
        have ib : i < input.order.cells.toList.length :=by omega
        have parent:=((rootedOfTree T root).mem_children_iff node c).mp member
        have ordered:=input.order_before c node parent
        have indexEq:=congrArg (fun v=>input.order.cells.toList.idxOf v) same
        rw [orderNodup.idxOf_getElem i ib] at indexEq
        have nodeIndex : input.order.cells.toList.idxOf node=remaining:=orderNodup.idxOf_getElem remaining listBound
        rw [nodeIndex,←indexEq] at ordered
        omega
      have nodeCount : state.pendingValue node=markedSubtreeCount (rootedOfTree T root) marks node :=by
        rw [invariant.2 node,markedSubtreeCount_eq]
        rw [show ((rootedOfTree T root).children node).map returned=
            ((rootedOfTree T root).children node).map (markedSubtreeCount (rootedOfTree T root) marks) from
          List.map_congr_left childComplete]
      let next:=(subtreeCountStep input state node).val
      let updated:=Function.update returned node (state.pendingValue node)
      have nextInvariant : CountInvariant input next marks updated:=subtreeCountStep_invariant input state marks returned node invariant zero
      have nextUnvisited : ∀u∈input.order.cells.toList.take remaining,updated u=0 :=by
        intro u member
        obtain ⟨i,hi,same⟩:=List.mem_take_iff_getElem.mp member
        have ib : i < input.order.cells.toList.length :=by omega
        have distinct : u≠node :=by
          intro equal
          have sameNodes : input.order.cells.toList[i]'ib=input.order.cells.toList[remaining]'listBound:=same.trans equal
          have positions:=congrArg (fun x=>input.order.cells.toList.idxOf x) sameNodes
          rw [orderNodup.idxOf_getElem i ib,orderNodup.idxOf_getElem remaining listBound] at positions
          omega
        change (Function.update returned node (state.pendingValue node)) u=0
        rw [Function.update_of_ne distinct]
        exact unvisited u (List.mem_take_iff_getElem.mpr ⟨i,by omega,same⟩)
      have nextComplete : ∀u,u∉input.order.cells.toList.take remaining →
          updated u=markedSubtreeCount (rootedOfTree T root) marks u :=by
        intro u absent
        by_cases same : u=node
        · subst u
          change (Function.update returned node (state.pendingValue node)) node=_
          rw [Function.update_self]
          exact nodeCount
        · change (Function.update returned node (state.pendingValue node)) u=_
          rw [Function.update_of_ne same]
          apply complete
          rw [List.take_succ_eq_append_getElem listBound,List.mem_append,List.mem_singleton]
          exact fun h=>h.elim absent (fun equal=>same equal)
      have tail:=ih (by omega) next updated nextInvariant nextUnvisited nextComplete
      rw [runSubtreeCounts]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,
        Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel,
        Comp.invoke_val,RetainedMSTSelectionInput.readOrder,readRetainedScalar_val]
      simpa only [next,node,Array.getElem_toList] using tail

end SSSP.Local.RetainedOwnerResidual
