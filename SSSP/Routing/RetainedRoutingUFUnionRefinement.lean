import SSSP.Routing.RetainedRoutingUFReferenceLaws
import SSSP.Routing.RetainedRoutingUFUnionCost

/-! Erased state relation for the concrete union driver. The reference state
is quantified only in Prop, never retained as a dynamic component-map closure. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

 def Refines (current : RoutingUFColumns capacity r live) (reference : SmallLargeUF r) : Prop :=
  ∃state : RetainedRoutingUF r reference live,ofState state=current

 theorem unite_refines {reference : SmallLargeUF r} {E : Finset (Sym2 (Fin r))}
    (state : RetainedRoutingUF r reference live) (inv : SLInv E reference) (u v : Fin r) :
    ((ofState state).unite u v).val.current.Refines (slUnion reference u v).val.2.2.2 :=by
  by_cases equal : reference.comp u=reference.comp v
  · have old : (slUnion reference u v).val.2.2.2=reference :=by
      simp [slUnion,Comp.bind_val',equal]
    rw [old]
    refine ⟨state,?_⟩
    simp [unite,ofState,readRetainedScalar_val,state.comp_eq,Comp.wordEq_val,Comp.emit_val,equal]
  · by_cases smaller : (reference.members (reference.comp u)).length≤
        (reference.members (reference.comp v)).length
    · rw [routingMergedReference_slUnion_left reference u v equal smaller]
      refine ⟨certifyMerge state inv (reference.comp u) (reference.comp v) equal
        (inv.comp_idem u) (inv.comp_idem v) _ _ rfl rfl,?_⟩
      rw [certifyMerge_columns]
      simp [unite,ofState,readRetainedScalar_val,state.comp_eq,state.size_eq,
        Comp.wordEq_val,Comp.wordLe_val,Comp.emit_val,equal,smaller,Fin.val_inj]
    · rw [routingMergedReference_slUnion_right reference u v equal smaller]
      refine ⟨certifyMerge state inv (reference.comp v) (reference.comp u) (Ne.symm equal)
        (inv.comp_idem v) (inv.comp_idem u) _ _ rfl rfl,?_⟩
      rw [certifyMerge_columns]
      simp [unite,ofState,readRetainedScalar_val,state.comp_eq,state.size_eq,
        Comp.wordEq_val,Comp.wordLe_val,Comp.emit_val,equal,smaller,Fin.val_inj]

end RoutingUFColumns
end SSSP.Routing
