import SSSP.Routing.RetainedRoutingBandRecordRows
import SSSP.Routing.RetainedRoutingBandsRefinement

/-! Erased anchor/class views of the very same owned band execution. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem buildRoutingBands_views {capacity n : ℕ} (G : PivotGraph)
    (readWeight : Fin n→Comp ℝ) (readRecord : Fin n→Comp (SampledEdgeRecord G))
    (weights : ∀i,(readWeight i).val=(readRecord i).val.weight) (exponent : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) :
    let actual:=(buildRoutingBands n readWeight exponent before live bounded disjoint space).val
    let paper:=(scanStoredSampleBands G exponent (routingBandRecordRows readRecord n 0 (by omega)) none 0 [] []).val
    actual.current.anchors.cells.toList.take actual.current.used=paper.anchors ∧
      actual.current.assigned.cells.toList.take actual.processed=paper.assigned.map Prod.fst :=by
  have actual:=buildRoutingBands_refines n readWeight exponent before live bounded disjoint space
  rw [routingBandReferencePass_records readWeight readRecord weights] at actual
  have paper:=routingBandReferenceRecords_paper G exponent (routingBandRecordRows readRecord n 0 (by omega)) none [] []
  exact ⟨actual.anchors_eq.trans paper.1,actual.classes_eq.trans paper.2⟩

end SSSP.Routing
