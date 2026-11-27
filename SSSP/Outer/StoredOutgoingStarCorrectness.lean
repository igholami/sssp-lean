import SSSP.Outer.StoredOutgoingStarSweep
import SSSP.Outer.StoredOutgoingStarPathCorrectness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (radial : StoredOuterRadialGraph data) (input : StoredOuterSeedInput D cert hmst)
  (partition : StoredAugmentedBlockPartition data)
  (trees : ∀B,EmbeddedBlockTree (storedReverseMacroFreeWeightedGraph radial.state.network)
    (fun v =>partition.stateBlock v=B))

theorem buildStoredOutgoingStarSweep_eq (z : AugState D cert hmst) :
    (buildStoredOutgoingStarSweep radial input partition trees).val (data.index z)=augO_star D cert hmst z := by
  apply storedOutgoingStar_eq_of_path_spec radial.state.network
    (buildStoredOutgoingStarSeeds radial input).val
    (buildStoredOutgoingStarSweep radial input partition trees).val
    (storedOutgoingStarSeeds_nonneg radial input) _ _
    (buildStoredOutgoingStarSweep_path_spec radial input partition trees) z
  · intro e y hm
    rw [storedOutgoingStarSeeds_eq]
    exact outgoingStarSeeds_offer D cert hmst e y hm
  · intro s d hs
    have hs' : (buildOutgoingStarSeeds D cert hmst).val
      (outerStateEquiv D cert hmst (data.index.symm s))=(d : WithTop ℝ) := by
      rw [←storedOutgoingStarSeeds_eq radial input,data.index.apply_symm_apply]
      exact hs
    obtain ⟨y,e,hi,hm,hw⟩ := outgoingStarSeeds_attained D cert hmst _ d hs'
    have hz : data.index.symm s=.ord y := (outerStateEquiv D cert hmst).injective hi
    refine ⟨y,e,?_,hm,hw⟩
    rw [←hz,data.index.apply_symm_apply]
end SSSP.Outer
