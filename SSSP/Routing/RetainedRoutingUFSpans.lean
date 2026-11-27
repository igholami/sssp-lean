import SSSP.Routing.RetainedRoutingUFUnion

set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

 def spans (state : RoutingUFColumns capacity r live) : List (ScalarSpan capacity) :=
  [state.tails.span,state.heads.span,state.sizes.span,state.next.span,state.comp.span]

 theorem merge_spans (state : RoutingUFColumns capacity r live)
    (small big : Fin r) (smallSize bigSize : ℕ) :
    (state.merge small big smallSize bigSize).val.spans=state.spans :=by
  unfold merge spans
  simp only [writeRetainedScalar_span,Comp.invoke_val]
  rw [(relabelRoutingChain _ _ _ _ _ _ _ _).val.property]

 theorem unite_spans (state : RoutingUFColumns capacity r live) (u v : Fin r) :
    (state.unite u v).val.current.spans=state.spans :=by
  unfold unite
  dsimp only
  split_ifs
  · rfl
  · simpa only [Comp.invoke_val] using merge_spans state _ _ _ _
  · simpa only [Comp.invoke_val] using merge_spans state _ _ _ _

end RoutingUFColumns
end SSSP.Routing
