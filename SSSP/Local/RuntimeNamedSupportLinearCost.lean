import SSSP.Local.RuntimeNamedSupportPreludeCost
import SSSP.Local.RuntimeNamedSupportSizes
import SSSP.Local.RuntimeNamedSupportWork
import SSSP.Local.RuntimeNameIndexCost

/-! Linear retained-name preparation follows from the actual pivot/state/grid
sizes and the operation bounds for its executed passes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
  (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (cache : StoredRadialTableCache (localRadialParams G T data.decomp))
  (computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp))

theorem buildRuntimeNamedSupportPrelude_linear_cost (hlarge : 2*(L G.n)^4< G.n) :
    (buildRuntimeNamedSupportPrelude data howner hpivots cache computed).cost ≤
      200000*G.n+98*(reducedGraph G T).m+52*computed.prepared.arcs.length+2 := by
  let index := buildOwnerStoredBottleneck data howner hpivots 1
  let output := buildRuntimeNamedSupportPrelude data howner hpivots cache computed
  have hn : computed.prepared.packing.arrays.inverse.size≤4*G.n := by
    have he := Fintype.card_congr computed.prepared.packing.index
    simp only [Fintype.card_fin] at he
    rw [←he]
    exact (localRadialParams G T data.decomp).card_stateVertex_le
  have hb0 : computed.prepared.partition.size≤ computed.prepared.packing.arrays.inverse.size := by
    have hinj : Function.Injective (fun B => computed.prepared.packing.index (computed.prepared.partition.representative B)) := by
      intro B C he
      exact (computed.prepared.partition.representative_eq B).symm.trans
        ((congrArg computed.prepared.partition.stateBlock he).trans (computed.prepared.partition.representative_eq C))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hb := hb0.trans hn
  have hpN : data.pivotVertices.length≤ G.n := by
    change data.pivotVertices.length≤(reducedGraph G T).n
    simpa only [Fintype.card_fin] using data.pivotVertices_nodup.length_le_card
  have hpCount : data.pivotVertices.length=data.decomp.A.card := by
    have hs : data.pivotVertices.toFinset=data.decomp.A := by
      ext v
      simpa only [List.mem_toFinset] using data.pivotVertices_mem v
    rw [←hs,List.toFinset_card_of_nodup data.pivotVertices_nodup]
  have hpcard : data.pivotVertices.length≤2*(1+G.n/(L G.n)^4) := by
    rw [hpCount]
    exact data.decomp.A_card_le
  have hk := buildOwnerStoredBottleneck_key_count data howner hpivots 1
  change index.val.size≤2*data.pivotVertices.length at hk
  have hkN : index.val.size≤2*G.n := by omega
  have hkcard : index.val.size≤4*(1+G.n/(L G.n)^4) := by omega
  have hg := buildRuntimeNamedSupportPrelude_grid_len (data := data) (computed := computed) (howner := howner) (hpivots := hpivots) (cache := cache)
  change output.val.grid.grid.len≤(26*L G.n+1)*index.val.size at hg
  have hw := runtimeNamedSupportWork_local_linear G.n computed.prepared.partition.size index.val.size
    output.val.grid.grid.len hlarge hb hkN hkcard hg
  have hi := buildRuntimeNameIndex_cost data howner hpivots hlarge
  change index.cost≤100000*G.n at hi
  have hc := buildRuntimeNamedSupportPrelude_cost data howner hpivots cache computed
  change output.cost≤ index.cost+10*G.n+98*(reducedGraph G T).m+
    (20*treeQueryOverhead+1193)*computed.prepared.partition.size+
    (20*treeQueryOverhead+137)*computed.prepared.packing.arrays.inverse.size+
    52*computed.prepared.arcs.length+7+
    ((Nat.log 2 computed.prepared.partition.size+1)*(100*(Nat.log 2 G.n+1)+73)+11+
      160*(Nat.log 2 G.n+1)+126+3*Nat.clog 2 (index.val.size+2)+61+5*(26*L G.n+1)+
      64*(Nat.clog 2 (output.val.grid.grid.len+2)+1))*index.val.size at hc
  change output.cost≤ _
  have hQ : 20*treeQueryOverhead+1193=1793 := by norm_num [treeQueryOverhead]
  have hQ2 : 20*treeQueryOverhead+137=737 := by norm_num [treeQueryOverhead]
  rw [hQ,hQ2] at hc
  omega
end SSSP.Local
