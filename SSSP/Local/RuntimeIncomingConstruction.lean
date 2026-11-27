import SSSP.Local.RuntimeQuotientConstruction
import SSSP.Outer.MacroSeedConstruction
import SSSP.Outer.DAGPropagation

/-! Incoming local macro values computed by endpoint seeds and an actual
topological DAG sweep, rather than reachability minima in an output field. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (LocalQuotientArcRecord P))
  (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
local notation "block" => (fun z : StateVertex P => partition.stateBlock (index z))

noncomputable def buildRuntimeIncomingValues : Comp (Fin partition.size → WithTop ℝ) :=
  let graph := buildRuntimeQuotient P index partition arcs
  let seeds := buildMacroSeeds P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w
  let sweep := propagateDAGMin graph.val (runtimeQuotient_isDAG P index partition arcs harcs) seeds.val
  {val := sweep.val,trace := graph.trace ++ seeds.trace ++ sweep.trace}

theorem buildRuntimeIncomingValues_correct (z : StateVertex P) :
    (buildRuntimeIncomingValues P index partition arcs harcs).val (block z) = I_0 P z := by
  let Q := (buildRuntimeQuotient P index partition arcs).val
  let seed := (buildMacroSeeds P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w).val
  let out := (propagateDAGMin Q (runtimeQuotient_isDAG P index partition arcs harcs) seed).val
  change out (block z) = I_0 P z
  have hp := propagateDAGMin_correct Q (runtimeQuotient_isDAG P index partition arcs harcs) seed
  have hs := buildMacroSeeds_correct P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w
  apply le_antisymm
  · cases hv : I_0 P z with
    | top => exact le_top
    | coe d =>
        obtain ⟨e,h,q,hm,hfree,hw⟩ := I_0_attained P hv
        have hreach : Q.Reachable (block (P.inNativeState h)) (block z) :=
          (runtimeQuotient_macroFreeReachable P index partition arcs harcs _ _).mpr ⟨q,hfree⟩
        have hseed := (hp (block z) (out (block z))).mp (le_refl _) _ hreach
        have hweight := (hs (block (P.inNativeState h)) (out (block z))).mp hseed e hm.1
          (by
            rcases hm.2 with he | he
            · exact Or.inl (congrArg (fun v => block (P.inNativeState v)) he)
            · exact Or.inr (congrArg (fun v => block (P.inNativeState v)) he))
        rw [hw] at hweight
        exact hweight
  · apply (hp (block z) (I_0 P z)).mpr
    intro B hreach
    apply (hs B (I_0 P z)).mpr
    intro e he hends
    rcases hends with hu | hv
    · have hpath : MacroFreeReachable P (P.inNativeState (G.u e)) z := by
        apply (runtimeQuotient_macroFreeReachable P index partition arcs harcs _ _).mp
        change Q.Reachable _ _
        exact Eq.mpr (congrArg (fun b : Fin Q.k => Q.Reachable b (block z)) hu) hreach
      exact I_0_le_of_pair P ⟨he,Or.inl rfl⟩ hpath
    · have hpath : MacroFreeReachable P (P.inNativeState (G.v e)) z := by
        apply (runtimeQuotient_macroFreeReachable P index partition arcs harcs _ _).mp
        change Q.Reachable _ _
        exact Eq.mpr (congrArg (fun b : Fin Q.k => Q.Reachable b (block z)) hv) hreach
      exact I_0_le_of_pair P ⟨he,Or.inr rfl⟩ hpath

theorem buildRuntimeIncomingValues_cost :
    (buildRuntimeIncomingValues P index partition arcs harcs).cost ≤
      9 * partition.size + 21 * arcs.length + 28 * G.m + 2 := by
  let Q := (buildRuntimeQuotient P index partition arcs).val
  let seed := (buildMacroSeeds P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w).val
  have hq := buildRuntimeQuotient_cost P index partition arcs
  have hs := buildMacroSeeds_cost P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w
  have hp := propagateDAGMin_cost Q (runtimeQuotient_isDAG P index partition arcs harcs) seed
  have hl : Q.l ≤ arcs.length := by
    change (filterLocalQuotientArcs P block arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change (propagateDAGMin Q (runtimeQuotient_isDAG P index partition arcs harcs) seed).cost ≤
    7 * partition.size + 12 * Q.l + 1 at hp
  unfold buildRuntimeIncomingValues
  simp only [Comp.cost,List.length_append]
  change (buildRuntimeQuotient P index partition arcs).cost +
    (buildMacroSeeds P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w).cost +
    (propagateDAGMin Q (runtimeQuotient_isDAG P index partition arcs harcs) seed).cost ≤ _
  omega

end SSSP.Local
