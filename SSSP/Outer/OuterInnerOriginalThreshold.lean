import SSSP.Outer.OuterInnerStrictBoundary
import SSSP.Primitives.GroupedConnectivity

/-! Exact original-weight threshold semantics at every emitted inner height.
Only the queried component is compared; unrelated interleaved streams may use
other grids. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

 def outerInnerOriginalRecords (out : OuterInnerForest p index parts terminals.trees) :
    List (WeightedMergeRecord parts.size) :=
  out.ordered.map fun e => (e.original.2.source,e.original.2.target,e.original.2.weight)

 theorem outerInner_records_strict_boundary
    (out : OuterInnerForest p index parts terminals.trees)
    (boundary : OuterInnerEvent p index parts terminals.trees) (hb : boundary∈out.stream.events)
    (u v : Fin parts.size)
    (hu : terminals.partition.part u=terminals.partition.part boundary.original.2.source) :
    Relation.EqvGen (strictWeightedRecordEdge out.records boundary.lower) u v ↔
      Relation.EqvGen (strictWeightedRecordEdge (outerInnerOriginalRecords terminals out) boundary.lower) u v := by
  apply eqvGen_congr_in_group terminals.partition.part ?_ ?_
    (terminals.partition.part boundary.original.2.source) ?_ hu
  · intro a b hab
    obtain ⟨w,hr,hw⟩ := hab
    exact OuterInnerForest.records_group_stable terminals out (a,b,w) hr
  · intro a b hab
    obtain ⟨w,hr,hw⟩ := hab
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
    have hs : e.original.2.source=a := congrArg Prod.fst heq
    have ht : e.original.2.target=b := congrArg (fun r : WeightedMergeRecord parts.size => r.2.1) heq
    rw [←hs,←ht]
    exact OuterInnerEvent.preserves_terminal p index parts terminals e
  · intro a b ha
    constructor
    · rintro ⟨w,hr,hw⟩
      rw [out.records_eq] at hr
      obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
      have hs : e.original.2.source=a := congrArg Prod.fst heq
      have ht : e.original.2.target=b := congrArg (fun r : WeightedMergeRecord parts.size => r.2.1) heq
      have hweight : e.lower=w := congrArg (fun r : WeightedMergeRecord parts.size => r.2.2) heq
      have hsame := OuterInnerEvent.same_group_block terminals e boundary (by rw [hs];exact ha)
      have hstrict := (OuterInnerStream.strict_boundary terminals out.stream e boundary
        (out.ordered_perm.mem_iff.mp he) hb hsame).mp (hweight.trans_lt hw)
      refine ⟨e.original.2.weight,List.mem_map.mpr ⟨e,he,?_⟩,hstrict⟩
      exact Prod.ext hs (Prod.ext ht rfl)
    · rintro ⟨w,hr,hw⟩
      obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
      have hs : e.original.2.source=a := congrArg Prod.fst heq
      have ht : e.original.2.target=b := congrArg (fun r : WeightedMergeRecord parts.size => r.2.1) heq
      have hweight : e.original.2.weight=w := congrArg (fun r : WeightedMergeRecord parts.size => r.2.2) heq
      have hsame := OuterInnerEvent.same_group_block terminals e boundary (by rw [hs];exact ha)
      have hstrict := (OuterInnerStream.strict_boundary terminals out.stream e boundary
        (out.ordered_perm.mem_iff.mp he) hb hsame).mpr (hweight.trans_lt hw)
      refine ⟨e.lower,?_,hstrict⟩
      rw [out.records_eq]
      exact List.mem_map.mpr ⟨e,he,Prod.ext hs (Prod.ext ht rfl)⟩

end SSSP.Outer
