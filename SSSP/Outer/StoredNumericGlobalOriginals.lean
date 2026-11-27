import SSSP.Outer.StoredNumericGlobalEvents

/-! Exact original-record specification of the executed numeric global stream.
No reconstructed event enumeration is substituted for the returned arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

 def relabelNumericRecord {n m : ℕ} (mapping : Fin n→Fin m) (r : WeightedMergeRecord n) : WeightedMergeRecord m :=
  (mapping r.1,mapping r.2.1,r.2.2)

 theorem relabelNumericGlobalEvents_original_map (out : StoredNumericGlobalTerminals prelude parts)
    (mapping : Fin (prep.special.size+G.n)→Fin (out.partition.size+G.n))
    (events : List (ClassifiedJoinRecord prelude.result.support.grid (prep.special.size+G.n))) :
    (relabelNumericGlobalEvents out mapping events).val.map ClassifiedJoinRecord.original=
      (events.map ClassifiedJoinRecord.original).map (relabelNumericRecord mapping) := by
  rw [relabelNumericGlobalEvents_originals,List.map_map]
  rfl

 theorem buildStoredNumericGlobalEvents_originals (out : StoredNumericGlobalTerminals prelude parts)
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    (buildStoredNumericGlobalEvents prelude parts out cuts hcuts).val.map ClassifiedJoinRecord.original=
      (((List.finRange prep.special.size).filterMap (outerActivationRecord prep.special.index stars.values.threshold)++
        cuts.map (outerCorridorRecord (D:=D) prep.special.size))++
        (List.finRange stars.blocks.size).flatMap (fun B =>if prelude.alignment.alignment.aligned B then
          (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)).val.map
            (storedNumericAlignedOriginal prelude parts) else [])).map (relabelNumericRecord (numericTerminalEndpoint out)) := by
  have hmap : (buildNumericTerminalEndpointMap out).val=numericTerminalEndpoint out :=
    funext (buildNumericTerminalEndpointMap_val out)
  simp only [buildStoredNumericGlobalEvents,Comp.bind_val',relabelNumericGlobalEvents_original_map,
    appendClassifiedEvents_val,List.map_append,buildStoredNumericActivationClasses_originals,
    buildStoredNumericCorridorClasses_originals,buildStoredNumericAlignedClasses_originals,hmap]

end SSSP.Outer
