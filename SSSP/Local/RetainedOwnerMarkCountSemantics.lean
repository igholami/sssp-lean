import SSSP.Local.RetainedOwnerMarkCount

/-! Mathematical meaning of the executed mark counter. List views below are
used only in propositions and proofs, never as inputs to the counting loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem countMarked_val (input : RetainedMSTSelectionInput G T root capacity live) (state : State input) :
    ∀remaining count (bound : remaining ≤ input.graph.nWord),
    (countMarked input state remaining count bound).val=count+
      (((state.marked.cells.toList).take remaining).map fun flag=>if flag then 1 else 0).sum :=by
  intro remaining
  induction remaining with
  | zero=>
      intro count bound
      rw [countMarked]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.emit_val,
        Nat.add_zero,List.take_zero,List.map_nil,List.sum_nil]
  | succ remaining ih=>
      intro count bound
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      rw [countMarked]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,
        Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel,
        Comp.invoke_val,incrementMarked_val,readRetainedScalar_val]
      rw [ih]
      rw [List.take_succ_eq_append_getElem (by
        simpa only [Array.length_toList,state.marked.size_eq] using indexBound)]
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
        Array.getElem_toList,Nat.add_zero]
      omega

end SSSP.Local.RetainedOwnerResidual
