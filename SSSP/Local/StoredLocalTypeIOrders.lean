import SSSP.Local.StoredSubthresholdTiny
import SSSP.Local.SmallComponentSort

/-! The source pipeline's actual tiny components drive per-component sorting.
The comparison factor is bounded by `log(localB²+2)` using the proved component
size bound; there is no comparison sort of the entire local join-event array. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

 theorem storedTypeI_component_size_bound (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (prelude : StoredLocalTypeIData p)
    (B : Fin computed.prepared.partition.size) (key : Fin (computed.trees B).block.graph.n) :
    (Finset.univ.filter fun v =>(prelude.components B).components.representative v=key).card≤localB G.n :=by
  let C : Finset (Fin (computed.trees B).block.graph.n):=Finset.univ.filter fun v=>
    (prelude.components B).components.representative v=key
  change C.card≤_
  by_cases hns : 2≤(computed.trees B).block.graph.n
  · by_cases hC : C.Nonempty
    · obtain ⟨u,hu⟩:=hC
      have hkey : (prelude.components B).components.representative u=key :=(Finset.mem_filter.mp hu).2
      have hcut : (prelude.cutoffs.2 B).value≤blockScale G T data.decomp
          (computed.prepared.partition.canonicalEquiv B) :=
        (prelude.cutoffs.2 B).le_scale.trans_eq (p.scales B).property
      have hs:=storedSubthreshold_component_card_lt hmst B (prelude.cutoffs.2 B).value hns hcut (prelude.components B) u
      change (Finset.univ.filter fun v=>(prelude.components B).components.representative v=key).card≤_
      simpa only [hkey] using hs.le
    · have he : C=∅ :=Finset.not_nonempty_iff_eq_empty.mp hC
      rw [he]
      simp
  · have hc : C.card≤(computed.trees B).block.graph.n :=by
      simpa only [Fintype.card_fin] using Finset.card_le_univ C
    exact hc.trans ((show (computed.trees B).block.graph.n≤1 by omega).trans (localB_pos G.n))

abbrev StoredLocalTypeIOrderTable (_p : RuntimeNamedSupportPrelude G T data computed) :=
  (B : Fin computed.prepared.partition.size)→
    Fin (computed.trees B).block.graph.n→List (Fin (computed.trees B).block.graph.m)

noncomputable def buildStoredLocalTypeIOrders (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) : Comp (StoredLocalTypeIOrderTable p) :=
  buildDependentTable (fun B=>sortSubthresholdEdgeBuckets (prelude.components B))

 theorem buildStoredLocalTypeIOrders_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (prelude : StoredLocalTypeIData p) :
    (buildStoredLocalTypeIOrders p prelude).cost≤2*computed.prepared.partition.size+
      ∑B : Fin computed.prepared.partition.size,
        (3*(computed.trees B).block.graph.n+
          (9+3*Nat.clog 2 ((localB G.n)^2+2))*(prelude.components B).retained.length) :=by
  rw [buildStoredLocalTypeIOrders,buildDependentTable_cost]
  have h : ((List.finRange computed.prepared.partition.size).map
      (fun B=>(sortSubthresholdEdgeBuckets (prelude.components B)).cost)).sum≤
      ∑B : Fin computed.prepared.partition.size,
        (3*(computed.trees B).block.graph.n+
          (9+3*Nat.clog 2 ((localB G.n)^2+2))*(prelude.components B).retained.length) :=by
    rw [←List.ofFn_eq_map,List.sum_ofFn]
    apply Finset.sum_le_sum
    intro B hB
    exact sortSubthresholdEdgeBuckets_cost (computed.trees B).block.tree (computed.trees B).selected_spec
      (computed.trees B).selected_nodup (prelude.components B) (localB G.n)
      (storedTypeI_component_size_bound p hmst prelude B)
  omega

theorem runtimeBlockGraph_sizes_sum :
    (∑B : Fin computed.prepared.partition.size,(computed.trees B).block.graph.n)=
      computed.prepared.packing.arrays.inverse.size :=by
  let f : (ΣB : Fin computed.prepared.partition.size,Fin (computed.trees B).block.graph.n)→
      Fin computed.prepared.packing.arrays.inverse.size :=fun x=>(computed.trees x.1).block.embed x.2
  have hf : Function.Bijective f :=by
    constructor
    · rintro ⟨B,i⟩ ⟨C,j⟩ he
      have hB : computed.prepared.partition.stateBlock ((computed.trees B).block.embed i)=B :=
        ((computed.trees B).block.range_iff _).mpr ⟨i,rfl⟩
      have hC : computed.prepared.partition.stateBlock ((computed.trees C).block.embed j)=C :=
        ((computed.trees C).block.range_iff _).mpr ⟨j,rfl⟩
      have hBC : B=C :=hB.symm.trans ((congrArg computed.prepared.partition.stateBlock he).trans hC)
      subst C
      have hij : i=j :=(computed.trees B).block.injective he
      subst j
      rfl
    · intro v
      obtain ⟨i,hi⟩:=((computed.trees (computed.prepared.partition.stateBlock v)).block.range_iff v).mp rfl
      exact ⟨⟨computed.prepared.partition.stateBlock v,i⟩,hi⟩
  have hc:=Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using hc

 theorem storedTypeI_retained_length_sum (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) :
    (∑B : Fin computed.prepared.partition.size,(prelude.components B).retained.length)≤
      computed.prepared.packing.arrays.inverse.size :=by
  calc
    (∑B : Fin computed.prepared.partition.size,(prelude.components B).retained.length)≤
        ∑B : Fin computed.prepared.partition.size,(computed.trees B).block.graph.n :=by
      apply Finset.sum_le_sum
      intro B hB
      have hr : (prelude.components B).retained.length≤(computed.trees B).selected.length :=by
        rw [(prelude.components B).retained_eq]
        exact List.length_filter_le _ _
      have ht:=((computed.trees B).block.tree).card_edges
        (show 1≤(computed.trees B).block.graph.n by have h:=(computed.trees B).block.root.isLt;omega)
      have hs : (computed.trees B).selected.length=((computed.trees B).block.tree).edges.card :=by
        rw [←(computed.trees B).selected_spec,List.toFinset_card_of_nodup (computed.trees B).selected_nodup]
      omega
    _ =computed.prepared.packing.arrays.inverse.size :=runtimeBlockGraph_sizes_sum (computed:=computed)

 theorem buildStoredLocalTypeIOrders_cost_packed (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (prelude : StoredLocalTypeIData p) :
    (buildStoredLocalTypeIOrders p prelude).cost≤2*computed.prepared.partition.size+
      (12+6*Nat.clog 2 (localB G.n+2))*computed.prepared.packing.arrays.inverse.size :=by
  have hc:=buildStoredLocalTypeIOrders_cost p hmst prelude
  have hn:=runtimeBlockGraph_sizes_sum (computed:=computed)
  have hr:=storedTypeI_retained_length_sum p prelude
  have hl:=componentSort_log_bound (localB G.n)
  have hs : (∑B : Fin computed.prepared.partition.size,
      (3*(computed.trees B).block.graph.n+
        (9+3*Nat.clog 2 ((localB G.n)^2+2))*(prelude.components B).retained.length))=
      3*(∑B : Fin computed.prepared.partition.size,(computed.trees B).block.graph.n)+
      (9+3*Nat.clog 2 ((localB G.n)^2+2))*(∑B : Fin computed.prepared.partition.size,(prelude.components B).retained.length) :=by
    rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  rw [hs,hn] at hc
  nlinarith

structure StoredLocalEventPrelude (G : PosGraph) (T : SpanningTree G.toMultigraph) where
  source : StoredLocalTypeIPrelude G T
  tinyOrder : StoredLocalTypeIOrderTable source.source.supportData

noncomputable def buildStoredLocalEventPrelude (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) : Comp (StoredLocalEventPrelude G T) :=
  Comp.bind (buildStoredLocalTypeIPrelude G T hmst hlarge) fun source =>
  Comp.bind (buildStoredLocalTypeIOrders source.source.supportData source.localData) fun order =>
    Comp.pure ⟨source,order⟩

end SSSP.Local
