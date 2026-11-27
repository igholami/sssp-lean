import SSSP.Local.RuntimeActiveStateFibers
import SSSP.Local.RuntimeJoinProjection

/-! Active-fiber path lifting for the full actual state/pivot join numbering. -/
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

 def runtimeJoinActive (W : ℝ) : JoinVertex G T data.decomp→Prop
  | .inl state =>runtimeActiveState p prelude W (computed.prepared.packing.index state)
  | .inr _ =>True

 theorem runtimeJoinActive_fiber (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n) (W : ℝ) (hW : 0<W)
    {u v : JoinVertex G T data.decomp} (ha : runtimeJoinActive p prelude W u)
    (he : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) u=
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) v) :
    runtimeJoinActive p prelude W v ∧Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W)) u v := by
  cases u with
  | inl s =>
    cases v with
    | inl t =>
      have hid := (runtimeJoinProjection_state_eq_iff packing (runtimeGlobalTerminalSpec p prelude representative) s t).mp he
      have hf := runtimeActiveState_fiber p prelude out representative hmst hlarge W hW ha hid
      refine ⟨hf.1,?_⟩
      apply (threshold_join_lt_iff_scc G T hmst data.decomp hW s t).mpr
      simpa only [Equiv.symm_apply_apply] using hf.2
    | inr pivot => exact False.elim ((runtimeJoinProjection_state_ne_pivot packing
        (runtimeGlobalTerminalSpec p prelude representative) s pivot) he)
  | inr pivot =>
    cases v with
    | inl s => exact False.elim ((runtimeJoinProjection_state_ne_pivot packing
        (runtimeGlobalTerminalSpec p prelude representative) s pivot) he.symm)
    | inr other =>
      have hp := runtimeJoinProjection_pivot_injective packing (runtimeGlobalTerminalSpec p prelude representative) he
      subst other
      exact ⟨True.intro,Relation.ReflTransGen.refl⟩

end SSSP.Local
