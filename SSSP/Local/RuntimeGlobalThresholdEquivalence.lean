import SSSP.Local.RuntimeGlobalJoinPathSoundness
import SSSP.Local.RuntimePaperJoinGlobalProjection

/-! Exact strict threshold semantics of actual global queries between distinct
computed terminal fibers. Both directions use the actually emitted records. -/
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

 theorem runtimeGlobalJoinOriginals_path_iff (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n) (W : ℝ) (hW : 0<W)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (u v : StateVertex (localRadialParams G T data.decomp))
    (hne : runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)≠
      runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v)) :
    Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) W)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl u))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl v)) ↔
      JoinConnected G T data.decomp (fun w =>w<W) u v := by
  constructor
  · intro h
    exact (runtimeGlobalJoinOriginals_path_sound p prelude out representative packing hmst hlarge W hW
      cuts (fun e he =>(hcuts e).mp he) u v hne h).2.2
  · exact paperJoinPath_project_connected p prelude representative packing cuts hcuts W

 theorem buildRuntimeGlobalJoinForest_strict_iff_scc (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (i : Fin p.grid.grid.len) (u v : StateVertex (localRadialParams G T data.decomp))
    (hne : runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)≠
      runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v)) :
    let global := (buildRuntimeGlobalJoinForest p prelude packing cuts (fun e he =>(hcuts e).mp he) hmst hlarge
      (runtimeGlobalTerminalSpec p prelude representative)).val
    (global.forest.index.query
      (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)))
      (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v)))).val<
        (p.grid.grid.base i : WithTop ℝ) ↔DirThresholdSCC G T data.decomp (fun w =>w<p.grid.grid.base i) u v := by
  dsimp only
  constructor
  · intro hq
    exact (threshold_join_lt_iff_scc G T hmst data.decomp (p.grid.grid.base_pos i) u v).mp
      (buildRuntimeGlobalJoinForest_strict_sound p prelude out representative packing hmst hlarge cuts
        (fun e he =>(hcuts e).mp he) i u v hne hq)
  · intro hscc
    have hjoin := (threshold_join_lt_iff_scc G T hmst data.decomp (p.grid.grid.base_pos i) u v).mpr hscc
    have hp := paperJoinPath_project_connected p prelude representative packing cuts hcuts (p.grid.grid.base i) hjoin
    let global := (buildRuntimeGlobalJoinForest p prelude packing cuts (fun e he =>(hcuts e).mp he) hmst hlarge
      (runtimeGlobalTerminalSpec p prelude representative)).val
    change (global.forest.index.query _ _).val<(p.grid.grid.base i : WithTop ℝ)
    rw [global.forest_eq]
    apply (buildClassedJoinForest_strict_boundary global.events i _ _).mpr
    change Relation.EqvGen (strictThresholdRecordEdge
      ((buildRuntimeGlobalJoinEvents p prelude packing cuts (fun e he =>(hcuts e).mp he) hmst hlarge
        (runtimeGlobalTerminalSpec p prelude representative)).val.map ClassifiedJoinRecord.original) (p.grid.grid.base i)) _ _
    rw [buildRuntimeGlobalJoinEvents_originals]
    have hp' : Relation.EqvGen (strictThresholdRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
        (runtimeGlobalTerminalSpec p prelude representative)) (p.grid.grid.base i))
        (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl u))
        (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl v)) :=
      Relation.EqvGen.mono (fun _ _ h =>h) _ _ hp
    simpa only [runtimeJoinProjection_state] using hp'

end SSSP.Local
