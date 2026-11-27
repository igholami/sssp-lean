import SSSP.Local.RuntimeNamedSupportLinearCost
import SSSP.Local.RuntimeThresholdComputationCost
import SSSP.Model.TauScaling

/-! Complete operation bound for the actually built owner/radial/threshold/
naming source used by the local forest pipeline. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

attribute [local irreducible] buildStoredLocalNamedSupports buildStoredLocalRadialCache
  computePreparedRuntimeThresholds buildRuntimeNamedSupportPrelude

theorem buildStoredLocalNamedSupports_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hlarge : 2*(L G.n)^4< G.n) :
    ((buildStoredLocalNamedSupports G T).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+302000)*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+161000*(G.n : ℝ)*tau G.n+12 := by
  let radial := buildStoredLocalRadialCache G T
  let owners := radial.val.owners
  let P := localRadialParams G T owners.decomp
  let computed := computePreparedRuntimeThresholds P radial.val.cache.tables
  have hb : 1≤ localB G.n := one_le_pow₀ (L_ge_one G.n)
  have ho : ∀v,owners.assignment.owner v=owners.decomp.owner v := by
    simpa only [owners,radial,buildStoredLocalRadialCache] using
      constructedOwner_owner_eq (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  have hp : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) := by
    simpa only [owners,radial,buildStoredLocalRadialCache] using
      constructedOwner_pivots (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  let supports := buildRuntimeNamedSupportPrelude owners ho hp radial.val.cache computed.val
  have hr := buildStoredLocalRadialCache_cost G T hlarge
  change (radial.cost : ℝ)≤ _ at hr
  have ht := computePreparedRuntimeThresholds_cost P radial.val.cache.tables
  change (computed.cost : ℝ)≤40000*(((reducedGraph G T).m : ℝ)+(G.n : ℝ)*tau (4*G.n)) at ht
  have hs := buildRuntimeNamedSupportPrelude_linear_cost (data := owners) (howner := ho) (hpivots := hp)
    (cache := radial.val.cache) (computed := computed.val) hlarge
  have hsR : (supports.cost : ℝ)≤200000*(G.n : ℝ)+98*((reducedGraph G T).m : ℝ)+
      52*(computed.val.prepared.arcs.length : ℝ)+2 := by exact_mod_cast hs
  have he : computed.val.prepared.arcs.length≤8*(reducedGraph G T).m+2*G.n :=
    by
      change computed.val.prepared.arcs.length≤8*(reducedGraph G T).m+2*(reducedGraph G T).n
      simpa only [computed,computePreparedRuntimeThresholds,prepareRuntimeRadialGraph] using
        enumerateStoredStateArcs_length_tight P radial.val.cache.tables
  have heR : (computed.val.prepared.arcs.length : ℝ)≤8*((reducedGraph G T).m : ℝ)+2*(G.n : ℝ) := by exact_mod_cast he
  have h4 := mul_le_mul_of_nonneg_left (tau_four_mul_le G.n) (Nat.cast_nonneg G.n : (0 : ℝ)≤ _)
  have hQ : (treeQueryOverhead : ℝ)=30 := by norm_num [treeQueryOverhead]
  rw [hQ] at hr
  have hc : ((buildStoredLocalNamedSupports G T).cost : ℝ)=
      (radial.cost : ℝ)+(computed.cost : ℝ)+(supports.cost : ℝ) := by
    simp only [buildStoredLocalNamedSupports,Comp.cost,List.length_append,Nat.cast_add]
    rfl
  rw [hc]
  nlinarith [(Nat.cast_nonneg G.n : (0 : ℝ)≤ _),
    (Nat.cast_nonneg (reducedGraph G T).m : (0 : ℝ)≤ _),tau_pos G.n]
end SSSP.Local
