import SSSP.Local.RuntimeMiddleJoinSources

/-! Strong retained-name scale bounds and frame coverage for significant
aligned-block events. All existence arguments here are erased correctness
proofs; the algorithm reads its returned name and cutoff caches. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
namespace RuntimeNamedSupportPrelude
variable (p : RuntimeNamedSupportPrelude G T data computed)
 theorem block_name_bounds_eight (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (hns : 2≤(computed.trees B).block.graph.n) :
    0<key ∧p.index.index.height name=key ∧
      (p.scales B).val≤(G.n : ℝ)^8*key := by
  have hs : (nameRuntimeAttachment p.index p.attachments.names B).val=some (record,name,key) :=by
    rw [←p.blockNames_eq]
    exact hname
  have hn:=namedRuntimeAttachment_bounds G T data.decomp hmst hlarge p.index computed.prepared
    p.base p.attachments B record name key hs
  have hfound:=(nameRuntimeAttachment_found p.index p.attachments.names B record name key).mp hs
  have hb:=p.attachments.found B record.1 record.2.1 record.2.2.1 record.2.2.2 hfound.1
  have hstate : (localRadialParams G T data.decomp).blockOf
      (computed.prepared.packing.index.symm record.2.1)=computed.prepared.partition.canonicalEquiv B :=by
    have hh:=computed.prepared.partition.canonicalEquiv_block (computed.prepared.packing.index.symm record.2.1)
    simp only [Equiv.apply_symm_apply,hb.1] at hh
    exact hh.symm
  have hns' : 2≤blockSize (localRadialParams G T data.decomp)
      (computed.prepared.partition.canonicalEquiv B) :=by
    rw [←stored_block_size (computed:=computed) B]
    exact hns
  have ha:=aligned_block_bounds G T hmst hlarge data.decomp hns' hstate hb.2.1 hn.1 hn.2.2.1
  refine ⟨hn.1,hn.2.2.2,?_⟩
  rw [(p.scales B).property]
  exact ha.1.trans ha.2.1

 theorem aligned_significant_support (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (prelude : StoredLocalTypeIData p) (B : Fin computed.prepared.partition.size)
    (i : Fin p.grid.grid.len) (hclass : (prelude.cutoffs.2 B).classID=some i)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (source : RuntimeMiddleJoinSource p prelude B) :
    ∃hv : name∈p.supports.map NamedSupportRow.name,
      p.grid.grid.base ⟨(p.grid.frames (p.catalogue.nameIndex name hv)).window.lo,
        (p.grid.frames (p.catalogue.nameIndex name hv)).lower_valid⟩ ≤ source.weight ∧
      source.weight ≤ p.catalogue.supports[(p.catalogue.nameIndex name hv).val].2 := by
  have hactive := (prelude.cutoffs.2 B).active
  rw [hclass] at hactive
  have hboth : (decide (2≤(computed.trees B).block.graph.n)&&prelude.cutoffs.1.val B)=true := hactive.symm
  have hns : 2≤(computed.trees B).block.graph.n := of_decide_eq_true (Bool.and_eq_true_iff.mp hboth).1
  have hmask := (Bool.and_eq_true_iff.mp hboth).2
  have hflag : (B,true)∈p.alignment.flags name := by
    obtain ⟨query,hq⟩ := (prelude.cutoffs.1.property B).mp hmask
    have hn := p.alignment.named query B true hq
    have he : name=query := by simpa only [hname,Option.map_some,Option.some.injEq] using hn
    rw [he]
    exact hq
  obtain ⟨hv,hlower,hupper⟩ := p.aligned_scale_support hmst hlarge B record name key hname hns hflag
  have hcut := (prelude.cutoffs.2 B).aligned i hclass
  let lower : Fin p.grid.grid.len := ⟨(p.grid.frames (p.catalogue.nameIndex name hv)).window.lo,
    (p.grid.frames (p.catalogue.nameIndex name hv)).lower_valid⟩
  have hindex : lower.val ≤ i.val := by
    by_contra hn
    have hlt : i.val < lower.val := by omega
    have hgap := p.grid.grid.base_strictMono hlt
    have hs := hcut.2
    rw [hcut.1] at hs
    change p.grid.grid.base lower ≤ (p.scales B).val at hlower
    linarith
  have hbase : p.grid.grid.base lower ≤ p.grid.grid.base i := by
    by_cases he : lower=i
    · rw [he]
    · have hne : lower.val≠i.val := fun h => he (Fin.ext h)
      have hlt : lower.val < i.val := by omega
      have hgap := p.grid.grid.base_strictMono hlt
      have hp := p.grid.grid.base_pos lower
      linarith
  have habove := source.above
  rw [hcut.1] at habove
  refine ⟨hv,hbase.trans habove,?_⟩
  have hn := p.block_name_bounds_eight hmst hlarge B record name key hname hns
  have hscale0 := (storedRuntimeBlockScale_pos p B hns).le
  have hpoly := (local_poly_factor_le G T hlarge data.decomp).1
  have hw := (runtimeBlockEdge_le_scale p hlarge B source.edge).trans
    (mul_le_mul_of_nonneg_right hpoly hscale0)
  rw [←source.weight_eq] at hw
  have hweight : source.weight ≤ (G.n : ℝ)^16*key := by
    calc
      _ ≤ (G.n : ℝ)^5*(p.scales B).val := hw
      _ ≤ (G.n : ℝ)^5*((G.n : ℝ)^8*key) := mul_le_mul_of_nonneg_left hn.2.2 (by positivity)
      _ = (G.n : ℝ)^13*key := by ring
      _ ≤ (G.n : ℝ)^16*key := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast G.n_pos : (1 : ℝ)≤G.n) (by norm_num : 13≤16)) hn.1.le
  obtain ⟨row,hr,hrow,hs⟩ := p.catalogue.support_at_name name hv
  rw [hs,row.upper_eq,hrow,hn.2.1]
  exact hweight

end RuntimeNamedSupportPrelude
end SSSP.Local
