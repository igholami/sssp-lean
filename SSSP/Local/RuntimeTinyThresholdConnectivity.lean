import SSSP.Local.RuntimeTinyJoinConnectivity
import SSSP.Local.RuntimeTinyForestStrict

/-! Actual tiny-component paths remain valid below every threshold at or
above their stored cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
namespace RuntimeTinyJoinEvents
variable (out : RuntimeTinyJoinEvents p prelude)

 theorem block_reachable_strict (B : Fin computed.prepared.partition.size) (W : ℝ)
    (hcut : (prelude.cutoffs.2 B).value≤W)
    {u v : Fin (computed.trees B).block.graph.n}
    (h : ReachableIn (computed.trees B).block.graph (prelude.components B).retained.toFinset u v) :
    Relation.EqvGen (strictWeightedRecordEdge out.records W)
      ((computed.trees B).block.embed u) ((computed.trees B).block.embed v) := by
  obtain ⟨walk,hw⟩ := h
  induction walk with
  | nil x => exact .refl _
  | @cons x y z e hxy rest ih =>
    have he : e∈(prelude.components B).retained := List.mem_toFinset.mp hw.1
    have hweight : (computed.trees B).block.graph.w e<W := by
      have hh := he
      rw [(prelude.components B).retained_eq,List.mem_filter] at hh
      exact (of_decide_eq_true hh.2).trans_le hcut
    have hrecord := out.contains_retained B e he
    have hrel : Relation.EqvGen (strictWeightedRecordEdge out.records W)
        ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))
        ((computed.trees B).block.embed ((computed.trees B).block.graph.v e)) :=
      .rel _ _ ⟨(computed.trees B).block.graph.w e,hrecord,hweight⟩
    rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hx,hy] at hrel
      exact .trans _ _ _ hrel (ih hw.2)
    · rw [hx,hy] at hrel
      exact .trans _ _ _ (.symm _ _ hrel) (ih hw.2)

 theorem representative_strict (B : Fin computed.prepared.partition.size) (W : ℝ)
    (hcut : (prelude.cutoffs.2 B).value≤W)
    (u v : Fin (computed.trees B).block.graph.n)
    (he : (prelude.components B).components.representative u=
      (prelude.components B).components.representative v) :
    Relation.EqvGen (strictWeightedRecordEdge out.records W)
      ((computed.trees B).block.embed u) ((computed.trees B).block.embed v) :=
  out.block_reachable_strict B W hcut (((prelude.components B).components.same_iff u v).mp he)

end RuntimeTinyJoinEvents
end SSSP.Local
