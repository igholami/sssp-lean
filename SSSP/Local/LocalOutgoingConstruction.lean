import SSSP.Local.LocalIncomingConstruction
import SSSP.Outer.IndexedSeedConstruction

/-! Outgoing local macro values. Macro endpoint minima are computed once on
physical vertices, copied through a supplied state-projection array, reduced
by block, and propagated on the actual reverse quotient DAG. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

noncomputable def copyLocalPhysicalValues {vertices states : ℕ}
    (physical : Fin states → Fin vertices) (values : Fin vertices → WithTop ℝ) :
    List (Fin states) → Comp (Fin states → WithTop ℝ)
  | [] => Comp.emitN .arrayWrite states (fun _ => ⊤)
  | i :: rest =>
      Comp.bind (copyLocalPhysicalValues physical values rest) fun out =>
      Comp.bind (Comp.emit .arrayRead (physical i)) fun vertex =>
      Comp.bind (Comp.emit .arrayRead (values vertex)) fun value =>
        Comp.emit .arrayWrite (Function.update out i value)

theorem copyLocalPhysicalValues_at {vertices states : ℕ}
    (physical : Fin states → Fin vertices) (values : Fin vertices → WithTop ℝ)
    (is : List (Fin states)) (i : Fin states) (hi : i ∈ is) :
    (copyLocalPhysicalValues physical values is).val i = values (physical i) := by
  induction is with
  | nil => cases hi
  | cons j rest ih =>
      simp only [copyLocalPhysicalValues,Comp.bind_val',Comp.emit_val]
      by_cases he : i = j
      · subst i
        exact Function.update_self ..
      · rw [Function.update_of_ne he]
        exact ih ((List.mem_cons.mp hi).resolve_left he)

theorem copyLocalPhysicalValues_cost {vertices states : ℕ}
    (physical : Fin states → Fin vertices) (values : Fin vertices → WithTop ℝ)
    (is : List (Fin states)) :
    (copyLocalPhysicalValues physical values is).cost = states + 3 * is.length := by
  induction is with
  | nil => simp [copyLocalPhysicalValues,Comp.emitN_cost]
  | cons i rest ih =>
      simp only [copyLocalPhysicalValues,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons]
      omega

variable {G : PosGraph} (P : RadialParams G)

noncomputable def buildLocalOutgoingSeeds {n b : ℕ} (physical : Fin n → Fin G.n)
    (stateBlock : Fin n → Fin b) : Comp (Fin b → WithTop ℝ) :=
  Comp.bind (buildMacroSeeds P.isMacro G.u G.v (fun v => v) G.w) fun minimum =>
  Comp.bind (copyLocalPhysicalValues physical minimum (List.finRange n)) fun values =>
    buildIndexedSeeds stateBlock values

theorem buildLocalOutgoingSeeds_correct {n b : ℕ} (physical : Fin n → Fin G.n)
    (stateBlock : Fin n → Fin b) (B : Fin b) (lo : WithTop ℝ) :
    lo ≤ (buildLocalOutgoingSeeds P physical stateBlock).val B ↔
      ∀ i, stateBlock i = B → ∀ e, P.isMacro e = true →
        (G.u e = physical i ∨ G.v e = physical i) → lo ≤ (G.w e : WithTop ℝ) := by
  unfold buildLocalOutgoingSeeds
  simp only [Comp.bind_val',buildIndexedSeeds_correct]
  constructor
  · intro h i hi e he hends
    have hv := h i hi
    rw [copyLocalPhysicalValues_at physical _ _ i (List.mem_finRange i)] at hv
    exact (buildMacroSeeds_correct P.isMacro G.u G.v (fun v => v) G.w (physical i) lo).mp hv e he hends
  · intro h i hi
    rw [copyLocalPhysicalValues_at physical _ _ i (List.mem_finRange i)]
    apply (buildMacroSeeds_correct P.isMacro G.u G.v (fun v => v) G.w (physical i) lo).mpr
    exact h i hi

theorem buildLocalOutgoingSeeds_cost {n b : ℕ} (physical : Fin n → Fin G.n)
    (stateBlock : Fin n → Fin b) :
    (buildLocalOutgoingSeeds P physical stateBlock).cost ≤
      b + G.n + 17 * n + 28 * G.m+2 := by
  have hm := buildMacroSeeds_cost P.isMacro G.u G.v (fun v => v) G.w
  have hi := buildIndexedSeeds_cost stateBlock
    (copyLocalPhysicalValues physical (buildMacroSeeds P.isMacro G.u G.v (fun v => v) G.w).val
      (List.finRange n)).val
  unfold buildLocalOutgoingSeeds
  simp only [Comp.bind_cost',copyLocalPhysicalValues_cost,List.length_finRange]
  omega

variable {n : ℕ} (index : StateVertex P ≃ Fin n)
  (block : StateVertex P → Fin P.numBlocks) (hblock : ∀ x, block x = P.blockOf x)
  (physical : Fin n → Fin G.n) (hphysical : ∀ i, physical i = P.statePhys (index.symm i))
  (stateBlock : Fin n → Fin P.numBlocks) (hstateBlock : ∀ i, stateBlock i = block (index.symm i))
  (arcs : List (LocalQuotientArcRecord P))
  (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)

noncomputable def buildLocalOutgoingValues : Comp (Fin P.numBlocks → WithTop ℝ) :=
  let graph := buildLocalQuotient P block arcs true
  let seeds := buildLocalOutgoingSeeds P physical stateBlock
  let sweep := propagateDAGMin graph.val (buildLocalReverseQuotient_isDAG P block hblock arcs harcs) seeds.val
  {val := sweep.val,trace := graph.trace ++ seeds.trace ++ sweep.trace}

include hphysical hstateBlock in
theorem buildLocalOutgoingValues_correct (z : StateVertex P) :
    (buildLocalOutgoingValues P block hblock physical stateBlock arcs harcs).val (block z) = O_0 P z := by
  let Q := (buildLocalQuotient P block arcs true).val
  let seed := (buildLocalOutgoingSeeds P physical stateBlock).val
  let out := (propagateDAGMin Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs) seed).val
  change out (block z) = O_0 P z
  have hp := propagateDAGMin_correct Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs) seed
  have hs := buildLocalOutgoingSeeds_correct P physical stateBlock
  apply le_antisymm
  · cases hv : O_0 P z with
    | top => exact le_top
    | coe d =>
        obtain ⟨e,y,q,hm,hfree,hw⟩ := O_0_attained P hv
        have hy : stateBlock (index y) = block y := by rw [hstateBlock,index.symm_apply_apply]
        have hpy : physical (index y) = P.statePhys y := by rw [hphysical,index.symm_apply_apply]
        have hreach : Q.Reachable (stateBlock (index y)) (block z) := by
          rw [hy]
          exact (buildLocalReverseQuotient_macroFreeReachable P block hblock arcs harcs _ _).mpr ⟨q,hfree⟩
        have hseed := (hp (block z) (out (block z))).mp (le_refl _) _ hreach
        have hweight := (hs _ _).mp hseed (index y) rfl e hm.1 (by simpa only [hpy] using hm.2)
        rw [hw] at hweight
        exact hweight
  · apply (hp (block z) (O_0 P z)).mpr
    intro B hreach
    apply (hs B (O_0 P z)).mpr
    intro i hi e he hends
    have hpath : MacroFreeReachable P z (index.symm i) := by
      apply (buildLocalReverseQuotient_macroFreeReachable P block hblock arcs harcs _ _).mp
      change Q.Reachable _ _
      rw [← hstateBlock,hi]
      exact hreach
    exact O_0_le_of_pair P ⟨he,by simpa only [hphysical] using hends⟩ hpath

theorem buildLocalOutgoingValues_cost :
    (buildLocalOutgoingValues P block hblock physical stateBlock arcs harcs).cost ≤
      9 * P.numBlocks + 21 * arcs.length + G.n + 17 * n + 28 * G.m + 3 := by
  let Q := (buildLocalQuotient P block arcs true).val
  let seed := (buildLocalOutgoingSeeds P physical stateBlock).val
  have hq := buildLocalQuotient_cost P block arcs true
  have hs := buildLocalOutgoingSeeds_cost P physical stateBlock
  have hp := propagateDAGMin_cost Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs) seed
  have hl : Q.l ≤ arcs.length := by
    change (filterLocalQuotientArcs P block arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change (propagateDAGMin Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs) seed).cost ≤
    7 * P.numBlocks + 12 * Q.l + 1 at hp
  unfold buildLocalOutgoingValues
  simp only [Comp.cost,List.length_append]
  change (buildLocalQuotient P block arcs true).cost +
    (buildLocalOutgoingSeeds P physical stateBlock).cost +
    (propagateDAGMin Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs) seed).cost ≤ _
  omega

end SSSP.Local
