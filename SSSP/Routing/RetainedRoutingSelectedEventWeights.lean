import SSSP.Routing.RetainedRoutingSelectedEvents

/-! Copied selected-event real weights are the original reader's weights.
These ordinary value lemmas add no real construction or comparison. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingSelectedEvents_weight {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference)
    (w : Sym2 (Fin r)→ℝ)
    (weights : ∀i,(readEvent i).val.weight=w s((readEvent i).val.source,(readEvent i).val.target)) :
    ∀event∈routingSelectedEvents readEvent state reference core selected,event.weight=w s(event.source,event.target) :=by
  intro event member
  obtain ⟨i,_,same⟩:=List.mem_map.mp member
  subst event
  simp only [readRoutingSelectedEvent,Comp.invoke_val]
  exact weights _

 theorem routingSelectedEvents_length_le {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) :
    (routingSelectedEvents readEvent state reference core selected).length≤r :=by
  rw [routingSelectedEvents_length]
  exact core.count_le

end SSSP.Routing
