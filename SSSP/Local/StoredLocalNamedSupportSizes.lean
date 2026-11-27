import SSSP.Local.RuntimeNamedSupportLinearCost
import SSSP.Local.RuntimePreparationDimensions

/-! Sizes of the actual support grid and the retained owner lists. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] buildStoredLocalNamedSupports buildStoredLocalRadialCache
  computePreparedRuntimeThresholds buildRuntimeNamedSupportPrelude

theorem OwnerConstructionData.pivots_length_le
    {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    data.pivotVertices.length≤G.n := by
  change data.pivotVertices.length≤(reducedGraph G T).n
  simpa only [Fintype.card_fin] using data.pivotVertices_nodup.length_le_card

theorem OwnerConstructionData.cuts_length_le
    {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    data.assignment.cutList.length≤G.n := by
  have hcard : data.assignment.cutList.length≤(reducedSpanningTree G T).edges.card := by
    rw [←List.toFinset_card_of_nodup data.assignment.cutList_nodup,data.assignment.cutList_spec]
    exact Finset.card_le_card (cutEdgeSet_subset _ _ _)
  have ht := (reducedSpanningTree G T).card_edges (reducedGraph G T).n_pos
  change data.assignment.cutList.length≤(reducedGraph G T).n
  omega

theorem buildStoredLocalNamedSupports_sizes (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hlarge : 2*(L G.n)^4<G.n) :
    let out := (buildStoredLocalNamedSupports G T).val
    out.supportData.index.size≤2*G.n ∧ out.supportData.grid.grid.len≤216*G.n := by
  let radial := buildStoredLocalRadialCache G T
  let owners := radial.val.owners
  let P := localRadialParams G T owners.decomp
  let computed := computePreparedRuntimeThresholds P radial.val.cache.tables
  have hb : 1≤localB G.n := one_le_pow₀ (L_ge_one G.n)
  have ho : ∀v,owners.assignment.owner v=owners.decomp.owner v := by
    simpa only [owners,radial,buildStoredLocalRadialCache] using
      constructedOwner_owner_eq (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  have hp : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) := by
    simpa only [owners,radial,buildStoredLocalRadialCache] using
      constructedOwner_pivots (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  let supports := buildRuntimeNamedSupportPrelude owners ho hp radial.val.cache computed.val
  unfold buildStoredLocalNamedSupports
  change supports.val.index.size≤2*G.n ∧ supports.val.grid.grid.len≤216*G.n
  have hk := buildOwnerStoredBottleneck_key_count owners ho hp 1
  have hindex : supports.val.index=(buildOwnerStoredBottleneck owners ho hp 1).val := by
    unfold supports buildRuntimeNamedSupportPrelude
    rfl
  rw [←hindex] at hk
  have hn := owners.pivots_length_le
  have hkey : supports.val.index.size≤4*(1+G.n/(L G.n)^4) := by
    have he : owners.pivotVertices.length=owners.decomp.A.card := by
      have hh : owners.pivotVertices.toFinset=owners.decomp.A := by
        ext v
        simpa only [List.mem_toFinset] using owners.pivotVertices_mem v
      rw [←hh,List.toFinset_card_of_nodup owners.pivotVertices_nodup]
    have ha := owners.decomp.A_card_le
    change owners.decomp.A.card≤2*(1+G.n/(L G.n)^4) at ha
    rw [he] at hk
    omega
  have hg := buildRuntimeNamedSupportPrelude_grid_len (data := owners) (computed := computed.val)
    (howner := ho) (hpivots := hp) (cache := radial.val.cache)
  change supports.val.grid.grid.len≤(26*L G.n+1)*supports.val.index.size at hg
  have hL := L_ge_one G.n
  have hL4 : L G.n≤(L G.n)^4 := Nat.le_self_pow (by decide) _
  have hprod := Nat.mul_le_mul_right ((L G.n)^4) hkey
  have hdiv := Nat.div_mul_le_self G.n ((L G.n)^4)
  have hkeyL : supports.val.index.size*L G.n≤8*G.n := by nlinarith
  constructor
  · omega
  · nlinarith
end SSSP.Local
