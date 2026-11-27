import SSSP.Outer.StoredOuterStarSeeds
import SSSP.Outer.StarSeedConstruction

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

theorem storedIncomingStarSeeds_nonneg (v : Fin data.size) :
    (0 : WithTop ℝ)≤(buildStoredIncomingStarSeeds radial input).val v := by
  apply (buildMacroSeeds_correct input.macroFlag input.source input.target radial.nativeEntry input.weight v 0).mpr
  intro e _ _
  rw [input.weight_eq]
  exact WithTop.coe_le_coe.mpr ((outerPrunedGraph D cert hmst).w_nonneg _)

theorem storedPhysicalStarMin_eq (v : Fin G.n) :
    (buildStoredPhysicalStarMin input).val v=(buildPhysicalStarMin D cert hmst).val v := by
  apply le_antisymm
  · apply (buildMacroSeeds_correct (outerRadialParams D cert hmst).isMacro
      (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (fun x => x)
      (outerPrunedGraph D cert hmst).w v _).mpr
    exact (buildStoredMacroSeeds_correct input (fun x => x) v _).mp (le_refl _)
  · apply (buildStoredMacroSeeds_correct input (fun x => x) v _).mpr
    exact (buildMacroSeeds_correct (outerRadialParams D cert hmst).isMacro
      (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (fun x => x)
      (outerPrunedGraph D cert hmst).w v _).mp (le_refl _)

theorem readStoredOutgoingStarSeed_at (physical : Fin G.n → WithTop ℝ) (z : AugState D cert hmst) :
    (readStoredOutgoingStarSeed radial physical (data.index z)).val=
      match z with
      | .ord y =>physical ((outerRadialParams D cert hmst).statePhys y)
      | _ =>⊤ := by
  rw [readStoredOutgoingStarSeed_val]
  cases z with
  | ord y =>
    have hv : (data.index (.ord y)).val=(ordinary.index y).val := by
      rw [data.index_eq]; rfl
    rw [if_pos (hv ▸ (ordinary.index y).isLt),radial.state.physical_eq,Equiv.symm_apply_apply]
    rfl
  | treeIn y =>
    have hv := data.treeIn_val y
    rw [if_neg (by rw [hv];omega)]
  | treeOut y =>
    have hv := data.treeOut_val y
    rw [if_neg (by rw [hv];omega)]

theorem storedOutgoingStarSeeds_eq (z : AugState D cert hmst) :
    (buildStoredOutgoingStarSeeds radial input).val (data.index z)=
      (buildOutgoingStarSeeds D cert hmst).val (outerStateEquiv D cert hmst z) := by
  rw [buildStoredOutgoingStarSeeds,Comp.bind_val',buildDependentTable_val,readStoredOutgoingStarSeed_at,
    outgoingStarSeeds_val]
  simp only [outgoingStarValues,Equiv.symm_apply_apply]
  cases z with
  | ord y => exact storedPhysicalStarMin_eq input _
  | treeIn y => rfl
  | treeOut y => rfl

theorem storedOutgoingStarSeeds_nonneg (v : Fin data.size) :
    (0 : WithTop ℝ)≤(buildStoredOutgoingStarSeeds radial input).val v := by
  rw [←data.index.apply_symm_apply v,storedOutgoingStarSeeds_eq]
  exact outgoingStarSeeds_nonneg D cert hmst _

theorem storedIncomingStarSeeds_eq (z : AugState D cert hmst) :
    (buildStoredIncomingStarSeeds radial input).val (data.index z)=
      (buildIncomingStarSeeds D cert hmst).val (outerStateEquiv D cert hmst z) := by
  have hend : ∀v : Fin G.n,radial.nativeEntry v=data.index z ↔
      starEntry D cert hmst v=outerStateEquiv D cert hmst z := by
    intro v
    rw [radial.native_eq]
    change data.index (.ord ((outerRadialParams D cert hmst).inNativeState v))=data.index z ↔
      outerStateEquiv D cert hmst (.ord ((outerRadialParams D cert hmst).inNativeState v))=
        outerStateEquiv D cert hmst z
    rw [data.index.injective.eq_iff,(outerStateEquiv D cert hmst).injective.eq_iff]
  have hspec : ∀lo : WithTop ℝ,lo≤(buildStoredIncomingStarSeeds radial input).val (data.index z) ↔
      lo≤(buildIncomingStarSeeds D cert hmst).val (outerStateEquiv D cert hmst z) := by
    intro lo
    change lo≤(buildMacroSeeds input.macroFlag input.source input.target radial.nativeEntry input.weight).val (data.index z) ↔ _
    rw [buildStoredMacroSeeds_correct]
    unfold buildIncomingStarSeeds
    rw [buildMacroSeeds_correct]
    simp only [hend]
  exact le_antisymm ((hspec _).mp (le_refl _)) ((hspec _).mpr (le_refl _))

end SSSP.Outer
