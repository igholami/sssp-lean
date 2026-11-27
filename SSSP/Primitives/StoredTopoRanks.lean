import SSSP.Outer.DAGPropagation
import SSSP.Primitives.PackedVertexEquiv

/-! Topological ranks read from an actual forward packing table. `idxOf` is
used only to verify the stored ranks, never as the returned implementation. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Outer
open scoped Classical

 theorem PackedVertexData.identifier_idxOf {n : ℕ} {vs : List (Fin n)} (data : PackedVertexData vs)
    (hnd : vs.Nodup) (v : Fin n) (hv : v∈vs) : (data.identifier v hv).val=vs.idxOf v := by
  have hlen : data.inverse.size=vs.length := by simpa only [Array.length_toList] using congrArg List.length data.inverse_eq
  have hi : (data.identifier v hv).val<vs.length := by rw [← hlen]; exact (data.identifier v hv).isLt
  have hget : vs[(data.identifier v hv).val]=v := by
    have hh : data.inverse.toList[(data.identifier v hv).val]'(by simpa only [Array.length_toList] using (data.identifier v hv).isLt)=v := by
      simpa only [Array.getElem_toList] using data.inverse_lookup v hv
    simpa only [data.inverse_eq] using hh
  have hh := hnd.idxOf_getElem (⟨(data.identifier v hv).val,hi⟩ : Fin vs.length) hi
  change vs.idxOf (vs[(data.identifier v hv).val])=(data.identifier v hv).val at hh
  rw [hget] at hh
  exact hh.symm

structure StoredTopoRanks (graph : Digraph) where
  rank : Fin graph.k → ℕ
  edge_lt : ∀u v,v∈graph.adj u → rank u<rank v

noncomputable def buildStoredTopoRanks (graph : Digraph) (hdag : graph.IsDAG) : Comp (StoredTopoRanks graph) := by
  let order := topoSortDAG graph hdag
  have hperm := (topoSortDAG_correct graph hdag).1
  have htop := (topoSortDAG_correct graph hdag).2
  have hnd : order.val.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hmem : ∀v,v∈order.val := fun v=>hperm.mem_iff.mpr (List.mem_finRange v)
  let packing := packVertices order.val hnd
  let rank : Fin graph.k → ℕ := fun v=>(packing.val.identifier v (hmem v)).val
  have hidx : ∀v,rank v=order.val.idxOf v := fun v=>packing.val.identifier_idxOf hnd v (hmem v)
  exact ⟨{
    rank := rank
    edge_lt := by intro u v he; rw [hidx,hidx]; exact htop u v he
  },order.trace++packing.trace⟩

 theorem buildStoredTopoRanks_cost (graph : Digraph) (hdag : graph.IsDAG) :
    (buildStoredTopoRanks graph hdag).cost≤12*graph.k+8*graph.l+1 := by
  have ht := topoSortDAG_cost_le graph hdag
  have hperm := (topoSortDAG_correct graph hdag).1
  have hlen : (topoSortDAG graph hdag).val.length=graph.k := by
    simpa only [List.length_finRange] using hperm.length_eq
  unfold buildStoredTopoRanks
  simp only [Comp.cost,List.length_append]
  change (topoSortDAG graph hdag).cost+(packVertices _ _).cost≤_
  rw [packVertices_cost,hlen]
  omega

end SSSP.Primitives
