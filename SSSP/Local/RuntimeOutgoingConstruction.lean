import SSSP.Local.RuntimeIncomingConstruction
import SSSP.Local.RuntimeReverseQuotient
import SSSP.Local.LocalOutgoingConstruction
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ} (index : StateVertex P ≃ Fin n)
  (partition : RuntimeBlockPartition P index)
  (physical : Fin n → Fin G.n) (hphysical : ∀i,physical i=P.statePhys (index.symm i))
  (arcs : List (LocalQuotientArcRecord P)) (harcs : ∀x y k,(x,y,k)∈arcs ↔ P.HasArc x y k)
local notation "block" => (fun z : StateVertex P => partition.stateBlock (index z))

noncomputable def buildRuntimeOutgoingValues : Comp (Fin partition.size → WithTop ℝ) :=
  let graph := buildRuntimeReverseQuotient P index partition arcs
  let seeds := buildLocalOutgoingSeeds P physical partition.stateBlock
  let sweep := propagateDAGMin graph.val (runtimeReverseQuotient_isDAG P index partition arcs harcs) seeds.val
  {val := sweep.val,trace := graph.trace ++ seeds.trace ++ sweep.trace}

include hphysical in
theorem buildRuntimeOutgoingValues_correct (z : StateVertex P) :
    (buildRuntimeOutgoingValues P index partition physical arcs harcs).val (block z) = O_0 P z := by
  let Q := (buildRuntimeReverseQuotient P index partition arcs).val
  let seed := (buildLocalOutgoingSeeds P physical partition.stateBlock).val
  let out := (propagateDAGMin Q (runtimeReverseQuotient_isDAG P index partition arcs harcs) seed).val
  change out (block z) = O_0 P z
  have hp := propagateDAGMin_correct Q (runtimeReverseQuotient_isDAG P index partition arcs harcs) seed
  have hs := buildLocalOutgoingSeeds_correct P physical partition.stateBlock
  apply le_antisymm
  · cases hv : O_0 P z with
    | top => exact le_top
    | coe d =>
        obtain ⟨e,y,q,hm,hfree,hw⟩ := O_0_attained P hv
        have hy : partition.stateBlock (index y) = block y := rfl
        have hpy : physical (index y) = P.statePhys y := by rw [hphysical,index.symm_apply_apply]
        have hreach : Q.Reachable (partition.stateBlock (index y)) (block z) := by
          rw [hy]
          exact (runtimeReverseQuotient_macroFreeReachable P index partition arcs harcs _ _).mpr ⟨q,hfree⟩
        have hseed := (hp (block z) (out (block z))).mp (le_refl _) _ hreach
        have hweight := (hs _ _).mp hseed (index y) rfl e hm.1 (by simpa only [hpy] using hm.2)
        rw [hw] at hweight
        exact hweight
  · apply (hp (block z) (O_0 P z)).mpr
    intro B hreach
    apply (hs B (O_0 P z)).mpr
    intro i hi e he hends
    have hpath : MacroFreeReachable P z (index.symm i) := by
      apply (runtimeReverseQuotient_macroFreeReachable P index partition arcs harcs _ _).mp
      change Q.Reachable _ _
      have hi' : block (index.symm i)=B := by simpa only [index.apply_symm_apply] using hi
      exact Eq.mpr (congrArg (fun b : Fin Q.k => Q.Reachable b (block z)) hi') hreach
    exact O_0_le_of_pair P ⟨he,by simpa only [hphysical] using hends⟩ hpath

theorem buildRuntimeOutgoingValues_cost :
    (buildRuntimeOutgoingValues P index partition physical arcs harcs).cost ≤
      9 * partition.size + 21 * arcs.length + G.n + 17 * n + 28 * G.m + 3 := by
  let Q := (buildRuntimeReverseQuotient P index partition arcs).val
  let seed := (buildLocalOutgoingSeeds P physical partition.stateBlock).val
  have hq := buildRuntimeReverseQuotient_cost P index partition arcs
  have hs := buildLocalOutgoingSeeds_cost P physical partition.stateBlock
  have hp := propagateDAGMin_cost Q (runtimeReverseQuotient_isDAG P index partition arcs harcs) seed
  have hl : Q.l ≤ arcs.length := by
    change (filterLocalQuotientArcs P block arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change (propagateDAGMin Q (runtimeReverseQuotient_isDAG P index partition arcs harcs) seed).cost ≤
    7 * partition.size + 12 * Q.l + 1 at hp
  unfold buildRuntimeOutgoingValues
  simp only [Comp.cost,List.length_append]
  change (buildRuntimeReverseQuotient P index partition arcs).cost +
    (buildLocalOutgoingSeeds P physical partition.stateBlock).cost +
    (propagateDAGMin Q (runtimeReverseQuotient_isDAG P index partition arcs harcs) seed).cost ≤ _
  omega

end SSSP.Local
