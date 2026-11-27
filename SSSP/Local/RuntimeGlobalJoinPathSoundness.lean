import SSSP.Local.RuntimeGlobalProjectionLift
import SSSP.Local.RuntimeGlobalJoinRecordSoundness
import SSSP.Local.ClassedJoinForestStrict
import SSSP.Local.RuntimeAlignedActivationBound

/-! Strict paths in the complete executed global stream lift to the paper's
local threshold join graph on the actual state packing. -/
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

 theorem runtimeGlobalJoinOriginals_path_sound_join (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n) (W : ℝ) (hW : 0<W)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (u v : JoinVertex G T data.decomp)
    (hne : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) u≠
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) v)
    (path : Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) W)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) u)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) v)) :
    runtimeJoinActive p prelude W u ∧runtimeJoinActive p prelude W v ∧
      Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W)) u v := by
  exact runtimeGlobalProjection_lift_join p prelude out representative packing hmst hlarge W hW _
    (runtimeGlobalJoinOriginals_edge_witness p prelude representative packing hmst cuts hcuts W) u v hne path

 theorem runtimeGlobalJoinOriginals_path_sound (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n) (W : ℝ) (hW : 0<W)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (u v : StateVertex (localRadialParams G T data.decomp))
    (hne : runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)≠
      runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v))
    (path : Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) W)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl u))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl v))) :
    runtimeJoinActive p prelude W (.inl u) ∧runtimeJoinActive p prelude W (.inl v) ∧
      JoinConnected G T data.decomp (fun w =>w<W) u v := by
  exact runtimeGlobalProjection_lift p prelude out representative packing hmst hlarge W hW _
    (runtimeGlobalJoinOriginals_edge_witness p prelude representative packing hmst cuts hcuts W) u v hne path

 theorem buildRuntimeGlobalJoinForest_strict_sound (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (i : Fin p.grid.grid.len) (u v : StateVertex (localRadialParams G T data.decomp))
    (hne : runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)≠
      runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v))
    (hq : let global := (buildRuntimeGlobalJoinForest p prelude packing cuts hcuts hmst hlarge
          (runtimeGlobalTerminalSpec p prelude representative)).val
      (global.forest.index.query
        (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)))
        (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v)))).val<
          (p.grid.grid.base i : WithTop ℝ)) :
    JoinConnected G T data.decomp (fun w =>w<p.grid.grid.base i) u v := by
  let global := (buildRuntimeGlobalJoinForest p prelude packing cuts hcuts hmst hlarge
    (runtimeGlobalTerminalSpec p prelude representative)).val
  change (global.forest.index.query
    (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)))
    (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v)))).val<
      (p.grid.grid.base i : WithTop ℝ) at hq
  rw [global.forest_eq] at hq
  have hp := (buildClassedJoinForest_strict_boundary global.events i
    (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)))
    (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v)))).mp
      hq
  change Relation.EqvGen (strictThresholdRecordEdge
    ((buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge
      (runtimeGlobalTerminalSpec p prelude representative)).val.map ClassifiedJoinRecord.original)
      (p.grid.grid.base i)) _ _ at hp
  rw [buildRuntimeGlobalJoinEvents_originals] at hp
  have hpath : Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) (p.grid.grid.base i))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl u))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl v)) := by
    rw [runtimeJoinProjection_state,runtimeJoinProjection_state]
    exact Relation.EqvGen.mono (fun _ _ h =>h) _ _ hp
  exact (runtimeGlobalJoinOriginals_path_sound p prelude out representative packing hmst hlarge _
    (p.grid.grid.base_pos i) cuts hcuts u v hne hpath).2.2

 theorem runtimeGlobalAligned_no_strict_path (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (u : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B)
    (v : JoinVertex G T data.decomp)
    (hne : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inl (computed.prepared.packing.index.symm u))≠
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) v) :
    ¬Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) (prelude.cutoffs.2 B).value)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inl (computed.prepared.packing.index.symm u)))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) v) := by
  intro path
  have hpos : 0<(prelude.cutoffs.2 B).value := by
    rw [((prelude.cutoffs.2 B).aligned i hclass).1]
    exact p.grid.grid.base_pos i
  have ha := (runtimeGlobalJoinOriginals_path_sound_join p prelude out representative packing hmst hlarge _ hpos
    cuts hcuts (.inl (computed.prepared.packing.index.symm u)) v hne path).1
  apply runtimeAligned_notActive p prelude hmst hlarge B i hclass u hu
  simpa only [runtimeJoinActive,Equiv.apply_symm_apply] using ha

end SSSP.Local
