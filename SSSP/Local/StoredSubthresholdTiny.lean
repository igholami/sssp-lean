import SSSP.Local.StoredLocalTypeIPrelude
import SSSP.Local.RuntimeMSTThresholdConnectivity

/-! The components returned by the actual selected-edge filter and union-find
are the tiny type-I components needed by the local hierarchy construction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

 theorem storedSubthreshold_reachable_intrastate
    (B : Fin computed.prepared.partition.size) (cutoff : ℝ)
    (out : StoredSubthresholdComponents (computed.trees B).block.graph (computed.trees B).selected cutoff)
    (u v : Fin (computed.trees B).block.graph.n)
    (heq : out.components.representative u=out.components.representative v) :
    Relation.ReflTransGen
      (fun x y : StateVertex (localRadialParams G T data.decomp) =>
        ∃e,(localRadialParams G T data.decomp).HasArc x y (.intrastate e) ∧(reducedGraph G T).w e<cutoff)
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed u))
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed v)) := by
  obtain ⟨walk,hw⟩:=(out.same_iff u v).mp heq
  clear heq
  induction walk with
  | nil =>exact .refl
  | @cons a b c e he rest ih =>
    have hm : e∈(computed.trees B).block.tree.edges :=by
      rw [←(computed.trees B).selected_spec]
      exact (Finset.mem_filter.mp hw.1).1
    have hb : (computed.trees B).block.graph.w e<cutoff :=(Finset.mem_filter.mp hw.1).2
    have hs : runtimeTreeThresholdStep (localRadialParams G T data.decomp)
        computed.prepared.packing.index computed.prepared.partition computed.prepared.arcs
        (fun B =>(computed.trees B).block) ((computed.trees B).block.graph.w e)
        (computed.prepared.packing.index.symm ((computed.trees B).block.embed a))
        (computed.prepared.packing.index.symm ((computed.trees B).block.embed b)) :=
      ⟨B,a,b,e,hm,he,(computed.prepared.packing.index.apply_symm_apply _).symm,
        (computed.prepared.packing.index.apply_symm_apply _).symm,le_rfl⟩
    obtain ⟨edge,hkind,hweight⟩:=runtimeTreeStep_intrastate (localRadialParams G T data.decomp)
      computed.prepared.packing.index computed.prepared.partition computed.prepared.arcs
      computed.prepared.arcs_complete (fun B =>(computed.trees B).block) hs
    exact Relation.ReflTransGen.head ⟨edge,hkind,hweight.trans_lt hb⟩ (ih hw.2)

 theorem storedSubthreshold_component_card_lt
    (hmst : T.IsMST) (B : Fin computed.prepared.partition.size) (cutoff : ℝ)
    (hns : 2≤(computed.trees B).block.graph.n)
    (hcut : cutoff≤blockScale G T data.decomp (computed.prepared.partition.canonicalEquiv B))
    (out : StoredSubthresholdComponents (computed.trees B).block.graph (computed.trees B).selected cutoff)
    (u : Fin (computed.trees B).block.graph.n) :
    (Finset.univ.filter fun v =>out.components.representative v=out.components.representative u).card<localB G.n := by
  let P:=localRadialParams G T data.decomp
  let block:=(computed.trees B).block
  let state : Fin block.graph.n→StateVertex P :=fun v=>computed.prepared.packing.index.symm (block.embed v)
  have hinj : Function.Injective state :=computed.prepared.packing.index.symm.injective.comp block.injective
  have hb : computed.prepared.partition.stateBlock (block.embed u)=B :=(block.range_iff _).mpr ⟨u,rfl⟩
  have hc:=computed.prepared.partition.canonicalEquiv_block (state u)
  have hh:=congrArg (fun v : Fin computed.prepared.packing.arrays.inverse.size =>
    computed.prepared.partition.canonicalEquiv (computed.prepared.partition.stateBlock v))
    (computed.prepared.packing.index.apply_symm_apply (block.embed u))
  have hx : P.blockOf (state u)=computed.prepared.partition.canonicalEquiv B :=
    hc.symm.trans (hh.trans (congrArg computed.prepared.partition.canonicalEquiv hb))
  have hns' : 2≤blockSize P (computed.prepared.partition.canonicalEquiv B) :=by
    rw [←RuntimeNamedSupportPrelude.stored_block_size (computed:=computed) B]
    exact hns
  have hs:=subthreshold_tiny_component_spec G T hmst data.decomp hns' hcut (state u) hx
  let Y : Finset (StateVertex P):=Finset.univ.filter fun y =>Relation.ReflTransGen
    (fun a b =>∃e,P.HasArc a b (.intrastate e) ∧(reducedGraph G T).w e<cutoff) (state u) y
  have hY : Y.card<localB G.n :=hs.2.2.2.2
  let C : Finset (Fin block.graph.n):=Finset.univ.filter fun v =>out.components.representative v=out.components.representative u
  have hsub : C.image state⊆Y :=by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,storedSubthreshold_reachable_intrastate B cutoff out u v
      (Finset.mem_filter.mp hv).2.symm⟩
  have hcard : C.card=(C.image state).card :=(Finset.card_image_of_injective C hinj).symm
  change C.card<localB G.n
  rw [hcard]
  exact (Finset.card_le_card hsub).trans_lt hY

end SSSP.Local
