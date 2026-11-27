import SSSP.Local.RuntimeNamedThetaSupport
import SSSP.Local.NamedSupportFrameLookup

/-! Relate stored block vertex counts and retained block names to the existing
local support bounds. These identifications occur only in erased proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

namespace RuntimeNamedSupportPrelude
variable (p : RuntimeNamedSupportPrelude G T data computed)

theorem stored_block_size (B : Fin computed.prepared.partition.size) :
    (computed.trees B).block.graph.n =
      blockSize (localRadialParams G T data.decomp) (computed.prepared.partition.canonicalEquiv B) := by
  let block:=(computed.trees B).block
  let index:=computed.prepared.packing.index
  let partition:=computed.prepared.partition
  let f : Fin block.graph.n →{z : StateVertex (localRadialParams G T data.decomp) //
      (localRadialParams G T data.decomp).blockOf z=partition.canonicalEquiv B} :=fun i=>⟨index.symm (block.embed i),by
    have hb : partition.stateBlock (block.embed i)=B :=(block.range_iff _).mpr ⟨i,rfl⟩
    have hc:=partition.canonicalEquiv_block (index.symm (block.embed i))
    have hh:=congrArg (fun v : Fin computed.prepared.packing.arrays.inverse.size =>
      partition.canonicalEquiv (partition.stateBlock v)) (index.apply_symm_apply (block.embed i))
    exact hc.symm.trans (hh.trans (congrArg partition.canonicalEquiv hb))⟩
  have hf : Function.Bijective f :=by
    constructor
    · intro i j he
      apply block.injective
      exact index.symm.injective (congrArg Subtype.val he)
    · intro z
      have hb : partition.stateBlock (index z.val)=B :=by
        apply partition.canonicalEquiv.injective
        rw [partition.canonicalEquiv_block,z.property]
      obtain ⟨i,hi⟩:=(block.range_iff _).mp hb
      refine ⟨i,Subtype.ext ?_⟩
      change index.symm (block.embed i)=z.val
      rw [hi,Equiv.symm_apply_apply]
  have hc:=Fintype.card_congr (Equiv.ofBijective f hf)
  simp only [Fintype.card_fin] at hc
  change block.graph.n=_
  rw [hc]
  unfold blockSize blockStates
  rw [Fintype.card_subtype]

 theorem block_name_bounds (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (hns : 2≤(computed.trees B).block.graph.n) :
    0<key ∧p.index.index.height name=key ∧
      (p.scales B).val≤(G.n : ℝ)^16*key := by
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
  have hN : (1 : ℝ)≤G.n :=by exact_mod_cast G.n_pos
  have hp : (G.n : ℝ)^8≤(G.n : ℝ)^16 :=pow_le_pow_right₀ hN (by omega)
  refine ⟨hn.1,hn.2.2.2,?_⟩
  rw [(p.scales B).property]
  exact ha.1.trans (ha.2.1.trans (mul_le_mul_of_nonneg_right hp hn.1.le))

 theorem aligned_scale_support (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (hns : 2≤(computed.trees B).block.graph.n) (hflag : (B,true)∈p.alignment.flags name) :
    ∃hv : name∈p.supports.map NamedSupportRow.name,
      p.grid.grid.base ⟨(p.grid.frames (p.catalogue.nameIndex name hv)).window.lo,
        (p.grid.frames (p.catalogue.nameIndex name hv)).lower_valid⟩≤(p.scales B).val ∧
      (p.scales B).val≤p.catalogue.supports[(p.catalogue.nameIndex name hv).val].2 := by
  have hn:=p.block_name_bounds hmst hlarge B record name key hname hns
  have hv:=p.positive_name name (by rw [hn.2.1];exact hn.1)
  refine ⟨hv,?_⟩
  obtain ⟨row,hr,hrow,hs⟩:=p.catalogue.support_at_name name hv
  have hlo:=(p.grid.frames (p.catalogue.nameIndex name hv)).lower_bounds.1
  have hselected : row.interval.1≤(p.scales B).val :=row.lower_le_selected B (by rwa [hrow])
  constructor
  · exact hlo.trans ((congrArg Prod.fst hs).trans_le hselected)
  · rw [hs,row.upper_eq,hrow,hn.2.1]
    exact hn.2.2

end RuntimeNamedSupportPrelude
end SSSP.Local
