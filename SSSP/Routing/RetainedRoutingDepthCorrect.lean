import SSSP.Routing.RetainedRoutingDepthConstruction
import SSSP.Routing.RetainedRoutingDepthScanCorrect

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem buildRoutingDepths_correct {capacity : ℕ} (size : ℕ)
    (readParent : Fin size→Comp ℕ) (valid : IncreasingRoutingParentWords readParent)
    (target : Fin size→ℕ)
    (root : ∀i,(readParent i).val=0 →target i=0)
    (parent : ∀i p,(readParent i).val=p.val+1 →target i=target p+1)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+size≤capacity) (i : Fin size) :
    (buildRoutingDepths size readParent valid before live bounded disjoint space).val.depths.cells[i.val]'(by
      rw [(buildRoutingDepths size readParent valid before live bounded disjoint space).val.depths.size_eq];exact i.isLt)=target i :=by
  let initial:=generateRetainedScalarArray .word before live bounded disjoint size space (fun _=>Comp.pure (0:ℕ))
  have processed : ∀j : Fin size,size ≤ j.val →initial.val.table.cells[j.val]'(by
      rw [initial.val.table.size_eq];exact j.isLt)=target j :=by intro j high;omega
  have final:=scanRoutingDepths_correct size readParent valid target root parent size le_rfl
    initial.val.table initial.val.owned processed i
  unfold buildRoutingDepths
  simp only [Comp.invoke_val]
  exact final

namespace RoutingDepthAllocation
variable {capacity size : ℕ} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

 def readDepth (result : RoutingDepthAllocation size before live) (i : Fin size) : Comp ℕ :=
  readRetainedScalar result.depths result.owned i

 theorem readDepth_cost (result : RoutingDepthAllocation size before live) (i : Fin size) :
    (result.readDepth i).cost=4 :=readRetainedScalar_cost _ _ _

 theorem readDepth_val (result : RoutingDepthAllocation size before live) (i : Fin size) :
    (result.readDepth i).val=result.depths.cells[i.val]'(by rw [result.depths.size_eq];exact i.isLt) :=
  readRetainedScalar_val _ _ _

end RoutingDepthAllocation
end SSSP.Routing
