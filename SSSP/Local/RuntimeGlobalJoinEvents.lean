import SSSP.Local.ClassedJoinForestStrict
import SSSP.Local.ClassedJoinForestQueryClass
import SSSP.Local.RuntimeAlignedJoinEvents
import SSSP.Local.RuntimeThetaJoinClasses
import SSSP.Local.RuntimeCorridorJoinClasses
import SSSP.Local.RuntimeJoinPacking
import SSSP.Local.ClassifiedEventRelabeling
import SSSP.Local.ClassOrderReconstructionCost
import SSSP.Local.ClassedJoinForestWitness

/-! Assemble the three global local-hierarchy streams from retained arrays,
then contract state endpoints through a materialized numeric table. -/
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
  (packing : PackedVertexData data.pivotVertices)
  (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)

noncomputable def buildRuntimeGlobalJoinEvents (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (terminal : Fin computed.prepared.packing.arrays.inverse.size → Fin computed.prepared.packing.arrays.inverse.size) :
    Comp (List (ClassifiedJoinRecord p.grid.grid (computed.prepared.packing.arrays.inverse.size+packing.inverse.size))) :=
  Comp.bind (buildRuntimeJoinEndpointMap (a := packing.inverse.size) terminal) fun endpoint =>
  Comp.bind (buildRuntimeThetaJoinClasses p hmst hlarge (runtimeJoinIndex packing)
      (List.finRange _)) fun theta =>
  Comp.bind (buildRuntimeCorridorJoinClasses p (runtimeJoinIndex packing) cuts hcuts) fun corridors =>
  Comp.bind (appendClassifiedEvents theta corridors) fun first =>
  Comp.bind (relabelClassifiedEvents endpoint first) fun contracted =>
  Comp.bind (buildRuntimeAlignedJoinEvents p prelude
      (fun v => endpoint (Fin.castAdd packing.inverse.size v)) hmst hlarge) fun aligned =>
    appendClassifiedEvents contracted aligned

structure RuntimeGlobalJoinForest where
  events : List (ClassifiedJoinRecord p.grid.grid (computed.prepared.packing.arrays.inverse.size+packing.inverse.size))
  forest : ClassedJoinForest events
  forest_eq : forest=(buildClassedJoinForest events).val
  leaf_injective : Function.Injective forest.index.leaf
  leaf_is_leaf : ∀r u,forest.index.forest.parent u≠some (forest.index.leaf r)
  height_parent : ∀u v,forest.index.forest.parent u=some v →forest.index.height u≤forest.index.height v
  leaf_zero : ∀u,forest.index.height (forest.index.leaf u)=0
  parent_positive : ∀u v,forest.index.forest.parent u=some v →0<forest.index.height v
  leaf_parent_event : ∀u q,forest.index.forest.parent (forest.index.leaf u)=some q →
    ∃e∈events,∃v,(v=e.original.1 ∨v=e.original.2.1) ∧v≠u ∧
      forest.index.forest.lca (forest.index.leaf u) (forest.index.leaf v)=some q

  strict_threshold : ∀i u v,(forest.index.query u v).val<(p.grid.grid.base i : WithTop ℝ) ↔
    Relation.EqvGen (strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (p.grid.grid.base i)) u v
  positive_query_class : ∀u v (H : ℝ),0<H →(forest.index.query u v).val=(H : WithTop ℝ) →
    ∃i : Fin p.grid.grid.len,p.grid.grid.base i=H

noncomputable def buildRuntimeGlobalJoinForest (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (terminal : Fin computed.prepared.packing.arrays.inverse.size → Fin computed.prepared.packing.arrays.inverse.size) :
    Comp (RuntimeGlobalJoinForest p packing) :=
  Comp.bind (buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge terminal) fun events =>
    let forest := buildClassedJoinForest events
    ⟨⟨events,forest.val,rfl,buildClassedJoinForest_leaf_injective events,
      buildClassedJoinForest_leaf_is_leaf events,
      buildClassedJoinForest_height_parent events,buildClassedJoinForest_leaf_zero events,
      buildClassedJoinForest_parent_positive events,
      buildClassedJoinForest_leaf_parent_event_witness events,
      buildClassedJoinForest_strict_boundary events,buildClassedJoinForest_positive_query_class events⟩,forest.trace⟩

end SSSP.Local
