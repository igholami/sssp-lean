import SSSP.Local.RuntimeJoinGlobalProjection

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
  (representative : RuntimeTinyRepresentativeArray p prelude)
  (packing : PackedVertexData data.pivotVertices)
  (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
local notation "project" => runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
local notation "records" => runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude representative)

include hcuts in
theorem paperJoinEdge_project_connected (W : ℝ) (a b : JoinVertex G T data.decomp)
    (he : JoinEdge G T data.decomp (fun w =>w<W) a b) :
    Relation.EqvGen (strictWeightedRecordEdge records W) (project a) (project b) := by
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      obtain ⟨w,hedge,hw⟩ := he
      have path := paperJoinEdge_to_runtime G T data.decomp computed.prepared.packing.index
        computed.prepared.partition computed.prepared.arcs computed.prepared.arcs_complete
        (fun B =>(computed.trees B).block) w (.inl x) (.inl y) ⟨w,hedge,le_rfl⟩
      exact runtimeJoinPath_project_connected p prelude representative packing cuts hcuts w W hw path
    | inr pivot =>
      obtain ⟨howner,th,hth,hw⟩ := he
      exact runtimeTheta_project_connected p prelude representative packing cuts W x pivot howner th hth hw
  | inr pivot =>
    cases b with
    | inl y =>
      obtain ⟨howner,th,hth,hw⟩ := he
      exact Relation.EqvGen.symm _ _
        (runtimeTheta_project_connected p prelude representative packing cuts W y pivot howner th hth hw)
    | inr other =>
      exact runtimeCorridor_project_connected p prelude representative packing cuts hcuts W pivot other he

include hcuts in
theorem paperJoinPath_project_connected (W : ℝ) {a b : JoinVertex G T data.decomp}
    (path : Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W)) a b) :
    Relation.EqvGen (strictWeightedRecordEdge records W) (project a) (project b) := by
  induction path with
  | refl => exact Relation.EqvGen.refl _
  | tail hpath hedge ih =>
      exact Relation.EqvGen.trans _ _ _ ih
        (paperJoinEdge_project_connected p prelude representative packing cuts hcuts W _ _ hedge)
end SSSP.Local
