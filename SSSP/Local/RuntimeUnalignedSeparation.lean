import SSSP.Local.RuntimeSeparateCoverage

/-! Actual unaligned flags imply a strict gap between every local edge and
its retained attachment name. No separate-grid cap invariant is assumed. -/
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

 theorem runtimeUnaligned_nameGap (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (hns : 2≤(computed.trees B).block.graph.n)
    (hunaligned : (prelude.cutoffs.2 B).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key)) :
    (p.scales B).val<key/(G.n : ℝ)^10 := by
  have hbound := p.block_name_bounds hmst hlarge B record name key hname hns
  have hnot : ¬key≤(G.n : ℝ)^10*(p.scales B).val := by
    intro hle
    have hflag := p.alignment.complete name B (by simp only [hname,Option.map_some]) (by rwa [hbound.2.1])
    have hmask := (prelude.cutoffs.1.property B).mpr ⟨name,hflag⟩
    have hactive := (prelude.cutoffs.2 B).active
    rw [hunaligned] at hactive
    simp only [Option.isSome_none,decide_eq_true hns,hmask,Bool.true_and] at hactive
    cases hactive
  apply (lt_div_iff₀ (pow_pos (by exact_mod_cast G.n_pos) 10)).mpr
  simpa only [mul_comm] using lt_of_not_ge hnot

 theorem runtimeUnaligned_scale_lt_halfName (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (hns : 2≤(computed.trees B).block.graph.n)
    (hunaligned : (prelude.cutoffs.2 B).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key)) :
    (p.scales B).val<key/2 := by
  have hg := runtimeUnaligned_nameGap p prelude hmst hlarge B hns hunaligned record name key hname
  have hs := (storedRuntimeBlockScale_pos p B hns).le
  have hn : (2 : ℝ)≤G.n := by
    have hh := nontrivial_L4_ge_32 G.n hlarge
    exact_mod_cast (by omega : 2≤G.n)
  have hn10 : (2 : ℝ)≤(G.n : ℝ)^10 := hn.trans (le_self_pow₀ (by linarith) (by decide : 10≠0))
  have hg' : (p.scales B).val*(G.n : ℝ)^10<key := (lt_div_iff₀ (by positivity)).mp hg
  have hh := mul_le_mul_of_nonneg_left hn10 hs
  nlinarith

 theorem runtimeUnaligned_edge_lt_halfName (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (hns : 2≤(computed.trees B).block.graph.n)
    (hunaligned : (prelude.cutoffs.2 B).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (e : Fin (computed.trees B).block.graph.m) : (computed.trees B).block.graph.w e<key/2 := by
  have hg := runtimeUnaligned_nameGap p prelude hmst hlarge B hns hunaligned record name key hname
  have hp := (p.block_name_bounds hmst hlarge B record name key hname hns).1
  have he := runtimeBlockEdge_le_scale p hlarge B e
  have hc := (local_poly_factor_le G T hlarge data.decomp).1
  have hs := (storedRuntimeBlockScale_pos p B hns).le
  have hcoeff : (computed.trees B).block.graph.w e≤(G.n : ℝ)^5*(p.scales B).val :=
    he.trans (mul_le_mul_of_nonneg_right hc hs)
  have hn : (2 : ℝ)≤G.n := by
    have hh := nontrivial_L4_ge_32 G.n hlarge
    exact_mod_cast (by omega : 2≤G.n)
  have hn5 : (2 : ℝ)≤(G.n : ℝ)^5 := by
    have hh : (G.n : ℝ)≤(G.n : ℝ)^5 := le_self_pow₀ (by linarith) (by decide : 5≠0)
    exact hn.trans hh
  have hn5p : 0<(G.n : ℝ)^5 := by positivity
  have hg' : (p.scales B).val*(G.n : ℝ)^10<key := (lt_div_iff₀ (by positivity)).mp hg
  have he' : (computed.trees B).block.graph.w e*(G.n : ℝ)^5<key := by
    have hh := mul_le_mul_of_nonneg_right hcoeff hn5p.le
    have heq : (G.n : ℝ)^5*(p.scales B).val*(G.n : ℝ)^5=
        (p.scales B).val*(G.n : ℝ)^10 := by ring
    rw [heq] at hh
    exact hh.trans_lt hg'
  have hw := (computed.trees B).block.graph.w_nonneg e
  nlinarith

end SSSP.Local
