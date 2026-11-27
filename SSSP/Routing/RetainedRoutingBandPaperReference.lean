import SSSP.Routing.RetainedRoutingBandReference
import SSSP.Routing.StoredSampleBandScan

/-! Erased compatibility of the compact band reference with the existing paper
record scan. No list is produced by the retained implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def routingBandReferenceRecords {G : PivotGraph} (exponent : ℕ) :
    List (SampledEdgeRecord G)→RoutingBandReference→RoutingBandReference
  | [],reference=>reference
  | record::rest,reference=>routingBandReferenceRecords exponent rest
      (routingBandReferenceStep exponent record.weight reference)

 theorem routingBandReferenceRecords_paper (G : PivotGraph) (exponent : ℕ)
    (records : List (SampledEdgeRecord G)) (current : Option (ℕ×ℝ))
    (anchors : List ℝ) (assigned : List (ℕ×SampledEdgeRecord G)) :
    let reference:=routingBandReferenceRecords exponent records ⟨current,anchors,assigned.map Prod.fst⟩
    let paper:=(scanStoredSampleBands G exponent records current anchors.length anchors assigned).val
    reference.anchorsRev.reverse=paper.anchors ∧reference.classesRev.reverse=paper.assigned.map Prod.fst :=by
  induction records generalizing current anchors assigned with
  | nil=>simp [routingBandReferenceRecords,scanStoredSampleBands,Comp.emitN_val,List.map_reverse]
  | cons record rest ih=>
    cases current with
    | none=>
      simp only [routingBandReferenceRecords,routingBandReferenceStep,routingBandReferenceReset,
        scanStoredSampleBands,Comp.bind_val',Comp.emitN_val,Comp.doubleReal_val]
      simpa only [List.length_cons,List.map_cons] using ih (some (anchors.length,(2:ℝ)^exponent*record.weight))
        (record.weight::anchors) ((anchors.length,record)::assigned)
    | some pair=>
      rcases pair with ⟨index,upper⟩
      simp only [routingBandReferenceRecords,routingBandReferenceStep,scanStoredSampleBands,
        Comp.bind_val',Comp.emitN_val,Comp.realLt,Comp.emit_val,decide_eq_true_eq]
      by_cases fits : record.weight<upper
      · simp only [fits,decide_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        simpa only [List.map_cons] using ih (some (index,upper)) anchors ((index,record)::assigned)
      · simp only [fits,decide_false,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emitN_val,Comp.doubleReal_val,routingBandReferenceReset]
        simpa only [List.length_cons,List.map_cons] using ih (some (anchors.length,(2:ℝ)^exponent*record.weight))
          (record.weight::anchors) ((anchors.length,record)::assigned)

end SSSP.Routing
