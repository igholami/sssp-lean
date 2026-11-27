import SSSP.Local.LocalQuotientConstruction
import SSSP.Outer.MacroSeedConstruction
import SSSP.Outer.DAGPropagation

/-! Incoming local macro values computed by endpoint seeds and an actual
topological DAG sweep, rather than reachability minima in an output field. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

variable {G : PosGraph} (P : RadialParams G)
  (block : StateVertex P → Fin P.numBlocks)
  (hblock : ∀ x, block x = P.blockOf x)
  (arcs : List (LocalQuotientArcRecord P))
  (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)

noncomputable def buildLocalIncomingValues : Comp (Fin P.numBlocks → WithTop ℝ) :=
  let graph := buildLocalQuotient P block arcs false
  let seeds := buildMacroSeeds P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w
  let sweep := propagateDAGMin graph.val (buildLocalQuotient_isDAG P block hblock arcs harcs) seeds.val
  {val := sweep.val,trace := graph.trace ++ seeds.trace ++ sweep.trace}

theorem buildLocalIncomingValues_correct (z : StateVertex P) :
    (buildLocalIncomingValues P block hblock arcs harcs).val (block z) = I_0 P z := by
  let Q := (buildLocalQuotient P block arcs false).val
  let seed := (buildMacroSeeds P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w).val
  let out := (propagateDAGMin Q (buildLocalQuotient_isDAG P block hblock arcs harcs) seed).val
  change out (block z) = I_0 P z
  have hp := propagateDAGMin_correct Q (buildLocalQuotient_isDAG P block hblock arcs harcs) seed
  have hs := buildMacroSeeds_correct P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w
  apply le_antisymm
  · cases hv : I_0 P z with
    | top => exact le_top
    | coe d =>
        obtain ⟨e,h,q,hm,hfree,hw⟩ := I_0_attained P hv
        have hreach : Q.Reachable (block (P.inNativeState h)) (block z) :=
          (buildLocalQuotient_macroFreeReachable P block hblock arcs harcs _ _).mpr ⟨q,hfree⟩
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
        apply (buildLocalQuotient_macroFreeReachable P block hblock arcs harcs _ _).mp
        change Q.Reachable _ _
        rw [hu]
        exact hreach
      exact I_0_le_of_pair P ⟨he,Or.inl rfl⟩ hpath
    · have hpath : MacroFreeReachable P (P.inNativeState (G.v e)) z := by
        apply (buildLocalQuotient_macroFreeReachable P block hblock arcs harcs _ _).mp
        change Q.Reachable _ _
        rw [hv]
        exact hreach
      exact I_0_le_of_pair P ⟨he,Or.inr rfl⟩ hpath

theorem buildLocalIncomingValues_cost :
    (buildLocalIncomingValues P block hblock arcs harcs).cost ≤
      9 * P.numBlocks + 21 * arcs.length + 28 * G.m + 2 := by
  let Q := (buildLocalQuotient P block arcs false).val
  let seed := (buildMacroSeeds P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w).val
  have hq := buildLocalQuotient_cost P block arcs false
  have hs := buildMacroSeeds_cost P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w
  have hp := propagateDAGMin_cost Q (buildLocalQuotient_isDAG P block hblock arcs harcs) seed
  have hl : Q.l ≤ arcs.length := by
    change (filterLocalQuotientArcs P block arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change (propagateDAGMin Q (buildLocalQuotient_isDAG P block hblock arcs harcs) seed).cost ≤
    7 * P.numBlocks + 12 * Q.l + 1 at hp
  unfold buildLocalIncomingValues
  simp only [Comp.cost,List.length_append]
  change (buildLocalQuotient P block arcs false).cost +
    (buildMacroSeeds P.isMacro G.u G.v (fun h => block (P.inNativeState h)) G.w).cost +
    (propagateDAGMin Q (buildLocalQuotient_isDAG P block hblock arcs harcs) seed).cost ≤ _
  omega

end SSSP.Local
