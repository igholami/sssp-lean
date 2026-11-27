import SSSP.Routing.RetainedRoutingUFUnionRefinement

/-! Transfer of the paper smaller-to-larger potential to actual column unions.
These are ordinary erased analysis lemmas, not algorithm inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

 theorem unite_metadata {reference : SmallLargeUF r}
    (state : RetainedRoutingUF r reference live) (u v : Fin r) :
    let actual:=((ofState state).unite u v).val
    let old:=(slUnion reference u v).val
    (actual.merged,actual.winner,actual.loser)=(old.1,old.2.1,old.2.2.1) :=by
  dsimp only
  by_cases equal : reference.comp u=reference.comp v
  · simp [unite,slUnion,ofState,Comp.bind_val',readRetainedScalar_val,state.comp_eq,state.size_eq,
      Comp.wordEq_val,Comp.wordLe_val,Comp.emit_val,Comp.emitN_val,equal,Fin.val_inj]
  · by_cases smaller : (reference.members (reference.comp u)).length≤
        (reference.members (reference.comp v)).length
    all_goals simp [unite,slUnion,ofState,Comp.bind_val',readRetainedScalar_val,state.comp_eq,state.size_eq,
      Comp.wordEq_val,Comp.wordLe_val,Comp.emit_val,Comp.emitN_val,equal,smaller,Fin.val_inj]

 theorem unite_amortized {reference : SmallLargeUF r} {E : Finset (Sym2 (Fin r))}
    (state : RetainedRoutingUF r reference live) (inv : SLInv E reference) (u v : Fin r) :
    ((ofState state).unite u v).cost+16*slPotential (slUnion reference u v).val.2.2.2≤
      56+16*slPotential reference :=by
  have cost:=unite_cost_reference state u v
  have referenceBound:=(slUnion_spec inv u v).2.2.2.2
  omega

 theorem unite_invariant {reference : SmallLargeUF r} {E : Finset (Sym2 (Fin r))}
    (state : RetainedRoutingUF r reference live) (inv : SLInv E reference) (u v : Fin r) :
    ∃next : SmallLargeUF r,SLInv (insert s(u,v) E) next ∧
      ((ofState state).unite u v).val.current.Refines next ∧
      ((ofState state).unite u v).cost+16*slPotential next≤56+16*slPotential reference :=by
  exact ⟨_,(slUnion_spec inv u v).1,unite_refines state inv u v,unite_amortized state inv u v⟩

end RoutingUFColumns
end SSSP.Routing
