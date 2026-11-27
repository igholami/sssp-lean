import SSSP.Local.RuntimeAlignedJoinEvents
import SSSP.Primitives.DependentTableValues

/-! Original weighted endpoints of the actually classified aligned streams. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
  {k : ℕ} (endpoint : Fin computed.prepared.packing.arrays.inverse.size → Fin k)

noncomputable def runtimeAlignedBlockOriginals (B : Fin computed.prepared.partition.size) :
    List (WeightedMergeRecord k) :=
  match (prelude.cutoffs.2 B).classID with
  | none => []
  | some _ => (readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h => h)).val.map
      (fun source =>(endpoint source.source,endpoint source.target,source.weight))

theorem buildRuntimeAlignedBlockEvents_originals (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) :
    (buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge B).val.map ClassifiedJoinRecord.original=
      runtimeAlignedBlockOriginals p prelude endpoint B := by
  unfold buildRuntimeAlignedBlockEvents runtimeAlignedBlockOriginals
  simp only [Comp.emit_val]
  split
  · rename_i hc
    simp only [hc,Comp.pure_val,List.map_nil]
  · rename_i i hc
    simp only [hc]
    split
    · rename_i hn
      exact False.elim ((alignedRuntimeBlock_named p prelude B i hc) hn)
    · rename_i record name key hn
      simp only [Comp.bind_val']
      exact classifyRuntimeAlignedJoinList_originals p prelude endpoint hmst hlarge B i hc record name key hn _

theorem buildRuntimeAlignedJoinEvents_originals (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    (buildRuntimeAlignedJoinEvents p prelude endpoint hmst hlarge).val.map ClassifiedJoinRecord.original=
      (List.finRange computed.prepared.partition.size).flatMap (runtimeAlignedBlockOriginals p prelude endpoint) := by
  unfold buildRuntimeAlignedJoinEvents
  rw [Comp.bind_val',readRuntimeAlignedJoinCache_val,List.map_flatMap]
  apply congrArg (List.flatMap · (List.finRange computed.prepared.partition.size))
  funext B
  rw [buildDependentTable_val,buildRuntimeAlignedBlockEvents_originals]
end SSSP.Local
