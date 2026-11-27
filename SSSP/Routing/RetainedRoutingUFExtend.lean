import SSSP.Routing.RetainedRoutingUFSpans
import SSSP.Primitives.RetainedScalarGeneration

/-! An allocation preserves the five current UF column permissions. This is a
fixed descriptor view; it constructs no new component map or array. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

 def extend {α : Type} {n : ℕ} {before : ScalarArena capacity}
    (state : RoutingUFColumns capacity r live) (allocation : RetainedScalarAllocation α n before live) :
    RoutingUFColumns capacity r (allocation.table.span::live) where
  comp:=state.comp
  next:=state.next
  sizes:=state.sizes
  heads:=state.heads
  tails:=state.tails
  compOwned:=allocation.preserveOwnership state.comp state.compOwned
  nextOwned:=allocation.preserveOwnership state.next state.nextOwned
  sizesOwned:=allocation.preserveOwnership state.sizes state.sizesOwned
  headsOwned:=allocation.preserveOwnership state.heads state.headsOwned
  tailsOwned:=allocation.preserveOwnership state.tails state.tailsOwned
  separate:=state.separate
  numComps:=state.numComps

 theorem extend_spans {α : Type} {n : ℕ} {before : ScalarArena capacity}
    (state : RoutingUFColumns capacity r live) (allocation : RetainedScalarAllocation α n before live) :
    (state.extend allocation).spans=state.spans :=rfl

end RoutingUFColumns
end SSSP.Routing
