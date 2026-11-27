import SSSP.Routing.RetainedRoutingUFExtend
import SSSP.Routing.RetainedRoutingUFUnionRefinement

set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

 theorem extend_refines {α : Type} {n : ℕ} {before : ScalarArena capacity}
    (state : RoutingUFColumns capacity r live) (reference : SmallLargeUF r)
    (refines : state.Refines reference) (allocation : RetainedScalarAllocation α n before live) :
    (state.extend allocation).Refines reference :=by
  obtain ⟨typed,same⟩:=refines
  subst state
  let current:=(ofState typed).extend allocation
  let certified : RetainedRoutingUF r reference (allocation.table.span::live) :={
    comp:=current.comp,next:=current.next,sizes:=current.sizes,heads:=current.heads,tails:=current.tails
    compOwned:=current.compOwned,nextOwned:=current.nextOwned,sizesOwned:=current.sizesOwned
    headsOwned:=current.headsOwned,tailsOwned:=current.tailsOwned,separate:=current.separate
    numComps:=current.numComps,numComps_eq:=typed.numComps_eq
    comp_eq:=typed.comp_eq,size_eq:=typed.size_eq,head_eq:=typed.head_eq,tail_eq:=typed.tail_eq,links:=typed.links }
  exact ⟨certified,rfl⟩

end RoutingUFColumns
end SSSP.Routing
