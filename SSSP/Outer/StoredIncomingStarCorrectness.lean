import SSSP.Outer.StoredIncomingStarSweep
import SSSP.Outer.StoredStarPathCorrectness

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
  (trees : ∀B,EmbeddedBlockTree (storedMacroFreeWeightedGraph radial.state.network)
    (fun v =>partition.stateBlock v=B))

theorem buildStoredIncomingStarSweep_eq (z : AugState D cert hmst) :
    (buildStoredIncomingStarSweep radial input partition trees).val (data.index z)=augI_star D cert hmst z := by
  apply storedIncomingStar_eq_of_path_spec radial.state.network
    (buildStoredIncomingStarSeeds radial input).val
    (buildStoredIncomingStarSweep radial input partition trees).val
    (storedIncomingStarSeeds_nonneg radial input) _ _
    (buildStoredIncomingStarSweep_path_spec radial input partition trees) z
  · intro e h hm
    change (buildStoredIncomingStarSeeds radial input).val
      (data.index (.ord ((outerRadialParams D cert hmst).inNativeState h))) ≤ _
    rw [storedIncomingStarSeeds_eq]
    exact incomingStarSeeds_offer D cert hmst e h hm
  · intro s d hs
    have hs' : (buildIncomingStarSeeds D cert hmst).val
      (outerStateEquiv D cert hmst (data.index.symm s))=(d : WithTop ℝ) := by
      rw [←storedIncomingStarSeeds_eq radial input,data.index.apply_symm_apply]
      exact hs
    obtain ⟨e,h,hm,hi,hw⟩ := incomingStarSeeds_attained D cert hmst _ d hs'
    have hz : data.index.symm s=.ord ((outerRadialParams D cert hmst).inNativeState h) :=
      (outerStateEquiv D cert hmst).injective hi
    refine ⟨e,h,hm,?_,hw⟩
    change s=data.index (.ord ((outerRadialParams D cert hmst).inNativeState h))
    rw [←hz,data.index.apply_symm_apply]
end SSSP.Outer
