import SSSP.Local.RetainedOwnerSeparatorRefinement

/-! The physical reverse-array sweep simulates the logical separator loop.
The logical list is an erased proof view of the retained parent order. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem run_refines_separator (input : RetainedMSTSelectionInput G T root capacity live) (blockWord : ℕ) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : State input) (logical : SeparatorState G.n),
    SeparatorRefines input state logical →
    (∀v∈input.order.cells.toList.take remaining,logical.returned v=0) →
    SeparatorRefines input (run input blockWord remaining bound state).val
      (separatorLoop (rootedOfTree T root).children blockWord
        (input.order.cells.toList.take remaining).reverse logical).val :=by
  have orderLength : input.order.cells.toList.length=G.n :=by
    simp only [Array.length_toList,input.order.size_eq]
  have orderNodup : input.order.cells.toList.Nodup :=input.order_perm.symm.nodup (List.nodup_finRange _)
  intro remaining
  induction remaining with
  | zero=>
      intro bound state logical relation unvisited
      rw [run]
      simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,
        List.take_zero,List.reverse_nil,separatorLoop] using relation
  | succ remaining ih=>
      intro bound state logical relation unvisited
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      have listBound : remaining< input.order.cells.toList.length :=by omega
      let node : Fin G.n:=input.order.cells.toList[remaining]'listBound
      have zero : logical.returned node=0 :=by
        apply unvisited
        apply List.mem_take_iff_getElem.mpr
        exact ⟨remaining,by omega,rfl⟩
      have nextRelation:=step_refines_separator input blockWord state logical node relation zero
      have nextUnvisited : ∀v∈input.order.cells.toList.take remaining,
          (separatorStep (rootedOfTree T root).children blockWord node logical).val.returned v=0 :=by
        intro v member
        obtain ⟨i,hi,same⟩:=List.mem_take_iff_getElem.mp member
        have earlier : i<remaining :=by omega
        have ib : i< input.order.cells.toList.length :=by omega
        have oldZero : logical.returned v=0 :=by
          apply unvisited
          exact List.mem_take_iff_getElem.mpr ⟨i,by omega,same⟩
        have distinct : v≠node :=by
          intro equal
          have sameNodes : input.order.cells.toList[i]'ib=input.order.cells.toList[remaining]'listBound :=
            same.trans equal
          have positions:=congrArg (fun x=>input.order.cells.toList.idxOf x) sameNodes
          rw [orderNodup.idxOf_getElem i ib,orderNodup.idxOf_getElem remaining listBound] at positions
          omega
        exact ((separatorStep_outside (rootedOfTree T root).children blockWord node v logical distinct).1).trans oldZero
      have tail:=ih (by omega) (step input blockWord state node).val
        (separatorStep (rootedOfTree T root).children blockWord node logical).val nextRelation nextUnvisited
      rw [run]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,
        Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel,
        Comp.invoke_val,RetainedMSTSelectionInput.readOrder,readRetainedScalar_val]
      rw [List.take_succ_eq_append_getElem listBound,List.reverse_append]
      simp only [List.reverse_singleton,List.singleton_append,separatorLoop,Comp.bind_val']
      simpa only [node,Array.getElem_toList] using tail

end SSSP.Local.RetainedOwnerResidual
