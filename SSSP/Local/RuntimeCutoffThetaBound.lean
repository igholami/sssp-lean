import SSSP.Local.StoredLocalTypeIPrelude

/-! Runtime cutoffs are below every finite attachment threshold in their
nonsingleton block. This is the activation invariant needed to lift paths
through actual tiny-component contraction. -/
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

 theorem runtimeCutoff_le_theta (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (hns : 2≤(computed.trees B).block.graph.n)
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : computed.prepared.partition.stateBlock s=B) (th : ℝ)
    (hth : theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=
      (th : WithTop ℝ)) : (prelude.cutoffs.2 B).value≤th := by
  let P := localRadialParams G T data.decomp
  let z := computed.prepared.packing.index.symm s
  have hz : P.blockOf z=computed.prepared.partition.canonicalEquiv B := by
    have h := computed.prepared.partition.canonicalEquiv_block z
    simpa only [z,Equiv.apply_symm_apply,hs] using h.symm
  have hns' : 2≤blockSize P (computed.prepared.partition.canonicalEquiv B) := by
    rw [←RuntimeNamedSupportPrelude.stored_block_size (computed := computed) B]
    exact hns
  have hpos := nonsingleton_block_pos G T data.decomp hns' hz
  obtain ⟨_,hscale,_⟩ := stateBlockScale_bounds G T data.decomp hpos
  rw [←blockScale_eq_stateBlockScale G T data.decomp _ hz] at hscale
  have hfinite := (local_supportbase G T hmst hlarge data.decomp z).1.mpr
    (by rw [hth];exact WithTop.coe_lt_top _)
  obtain ⟨base,hbase⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfinite)
  have hbound := ((local_supportbase G T hmst hlarge data.decomp z).2 base th hbase.symm hth).1
  have hcut := (prelude.cutoffs.2 B).le_scale
  rw [(p.scales B).property] at hcut
  exact hcut.trans (hscale.trans hbound)

end SSSP.Local
