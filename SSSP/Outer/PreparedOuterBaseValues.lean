import SSSP.Outer.StoredOuterBaseCost
import SSSP.Outer.StoredOuterGraphPreparationCost
import SSSP.Model.TauScaling

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}

noncomputable def buildPreparedOuterBaseValues (prep : StoredOuterGraphPreparation D cert hmst tables) :
    Comp (OuterBaseValues D cert hmst) :=
  buildStoredOuterBaseValues prep.radial.state.network (storedOuterSeedInput prep.edges.incidences)

theorem buildStoredOuterGraphPreparation_network_size
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n → ℝ) (hc : ∀v, coordinate v = J D cert v) :
    (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val.radial.state.network.arcs.size ≤
      8 * G.m + 9 * G.n := by
  let retained := buildStoredOuterPrunedEdges D cert tables coordinate hc
  let edges := buildStoredOuterEdgeTables D cert hmst tables retained
  let ordinary := prepareStoredOuterOrdinaryGraph (hmst := hmst) edges.val.incidences coordinate hc
  let special := buildStoredAugmentedStatePacking D cert hmst tables ordinary.val.packing
  let index := buildStoredPrunedEdgeIndex D cert edges.val.incidences
  have hn := buildStoredAugmentedNetwork_size special.val edges.val.incidences tree index.val
    ordinary.val.arcs ordinary.val.arcs_complete
  have ha := prepareStoredOuterOrdinaryGraph_arcs_le (hmst := hmst) edges.val.incidences coordinate hc
  change ordinary.val.arcs.length ≤ 8 * G.m + 2 * G.n at ha
  change (buildStoredAugmentedNetwork special.val edges.val.incidences tree index.val
    ordinary.val.arcs ordinary.val.arcs_complete).val.arcs.size ≤ _
  omega

theorem buildPreparedOuterBaseValues_cost
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n → ℝ) (hc : ∀v, coordinate v = J D cert v) :
    ((buildPreparedOuterBaseValues
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val).cost : ℝ) ≤
      20000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  let prep := (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val
  have hb := buildStoredOuterBaseValues_cost prep.radial.state.network
    (storedOuterSeedInput prep.edges.incidences)
  have he := buildStoredOuterGraphPreparation_network_size (hmst := hmst) (tables := tables) tree coordinate hc
  have hn := prep.special.size_le
  have heR : (prep.radial.state.network.arcs.size : ℝ) ≤ 8 * (G.m : ℝ) + 9 * (G.n : ℝ) := by
    exact_mod_cast he
  have hnR : (prep.special.size : ℝ) ≤ 6 * (G.n : ℝ) := by exact_mod_cast hn
  have ht : tau prep.special.size ≤ 2 * tau G.n :=
    (tau_mono hn).trans (SSSP.Model.tau_six_mul_le G.n)
  have hprod : (prep.special.size : ℝ) * tau prep.special.size ≤ 12 * (G.n : ℝ) * tau G.n := by
    have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg prep.special.size : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_right hnR
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt (tau_pos G.n)))
    nlinarith
  have hm := outerPrunedGraph_m_le D cert hmst
  have hmR : ((outerPrunedGraph D cert hmst).m : ℝ) ≤ G.m := by exact_mod_cast hm
  have hng : (1 : ℝ) ≤ G.n := by exact_mod_cast G.n_pos
  have hmg : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
  have hτ := tau_ge_two G.n
  change ((buildPreparedOuterBaseValues prep).cost : ℝ) ≤ _
  change ((buildPreparedOuterBaseValues prep).cost : ℝ) ≤ _ at hb
  nlinarith

end SSSP.Outer
