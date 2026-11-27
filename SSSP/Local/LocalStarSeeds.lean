import SSSP.Local.LocalMacroFreeGraph
import SSSP.Local.ThresholdComponents
import SSSP.Outer.MacroSeedConstruction
import SSSP.Outer.IndexedSeedConstruction

/-! Native incoming and all-copy outgoing seeds for local bottleneck sweeps. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ} (index : StateVertex P ≃ Fin n)

noncomputable def buildLocalIncomingStarSeeds : Comp (Fin n → WithTop ℝ) :=
  buildMacroSeeds P.isMacro G.u G.v (fun h => index (P.inNativeState h)) G.w

noncomputable def buildLocalOutgoingStarSeeds : Comp (Fin n → WithTop ℝ) :=
  Comp.bind (buildMacroSeeds P.isMacro G.u G.v (fun h => h) G.w) fun physical =>
    buildIndexedSeeds (fun i => i) (fun i => physical (P.statePhys (index.symm i)))

@[simp] theorem buildLocalOutgoingStarSeeds_val :
    (buildLocalOutgoingStarSeeds P index).val = fun i =>
      (buildMacroSeeds P.isMacro G.u G.v (fun h => h) G.w).val (P.statePhys (index.symm i)) := by
  simp only [buildLocalOutgoingStarSeeds, Comp.bind_val', buildIndexedSeeds_id_val]

theorem localIncomingStarSeeds_nonneg :
    ∀ i, (0 : WithTop ℝ) ≤ (buildLocalIncomingStarSeeds P index).val i := by
  intro i
  apply (buildMacroSeeds_correct P.isMacro G.u G.v (fun h => index (P.inNativeState h)) G.w i 0).mpr
  intro e he hentry
  exact WithTop.coe_le_coe.mpr (G.w_nonneg e)

theorem localOutgoingStarSeeds_nonneg :
    ∀ i, (0 : WithTop ℝ) ≤ (buildLocalOutgoingStarSeeds P index).val i := by
  intro i
  rw [buildLocalOutgoingStarSeeds_val]
  apply (buildMacroSeeds_correct P.isMacro G.u G.v (fun h => h) G.w _ 0).mpr
  intro e he hentry
  exact WithTop.coe_le_coe.mpr (G.w_nonneg e)

theorem localIncomingStarSeeds_offer (e : Fin G.m) (h : Fin G.n) (he : IsMacroEndpoint P e h) :
    (buildLocalIncomingStarSeeds P index).val (index (P.inNativeState h)) ≤ (G.w e : WithTop ℝ) := by
  apply (buildMacroSeeds_correct P.isMacro G.u G.v (fun h => index (P.inNativeState h)) G.w _ _).mp
    (le_refl _) e he.1
  exact he.2.imp (congrArg (fun h => index (P.inNativeState h)))
    (congrArg (fun h => index (P.inNativeState h)))

theorem localOutgoingStarSeeds_offer (e : Fin G.m) (z : StateVertex P)
    (he : IsMacroEndpoint P e (P.statePhys z)) :
    (buildLocalOutgoingStarSeeds P index).val (index z) ≤ (G.w e : WithTop ℝ) := by
  rw [buildLocalOutgoingStarSeeds_val]
  simp only [index.symm_apply_apply]
  exact (buildMacroSeeds_correct P.isMacro G.u G.v (fun h => h) G.w _ _).mp
    (le_refl _) e he.1 he.2

theorem localIncomingStarSeeds_attained (i : Fin n) (d : ℝ)
    (hd : (buildLocalIncomingStarSeeds P index).val i = (d : WithTop ℝ)) :
    ∃ e h, IsMacroEndpoint P e h ∧ i = index (P.inNativeState h) ∧ G.w e = d := by
  obtain ⟨e,he,hw,hentry⟩ := buildMacroSeeds_attained P.isMacro G.u G.v
    (fun h => index (P.inNativeState h)) G.w i d hd
  rcases hentry with hu | hv
  · exact ⟨e,G.u e,⟨he,Or.inl rfl⟩,hu.symm,hw⟩
  · exact ⟨e,G.v e,⟨he,Or.inr rfl⟩,hv.symm,hw⟩

theorem localOutgoingStarSeeds_attained (i : Fin n) (d : ℝ)
    (hd : (buildLocalOutgoingStarSeeds P index).val i = (d : WithTop ℝ)) :
    ∃ (z : StateVertex P) (e : Fin G.m), i = index z ∧ IsMacroEndpoint P e (P.statePhys z) ∧ G.w e = d := by
  rw [buildLocalOutgoingStarSeeds_val] at hd
  obtain ⟨e,he,hw,hend⟩ := buildMacroSeeds_attained P.isMacro G.u G.v
    (fun h => h) G.w _ d hd
  exact ⟨index.symm i,e,(index.apply_symm_apply i).symm,⟨he,hend⟩,hw⟩

theorem buildLocalIncomingStarSeeds_cost :
    (buildLocalIncomingStarSeeds P index).cost ≤ n + 28*G.m+1 :=
  buildMacroSeeds_cost P.isMacro G.u G.v (fun h => index (P.inNativeState h)) G.w

theorem buildLocalOutgoingStarSeeds_cost :
    (buildLocalOutgoingStarSeeds P index).cost ≤ G.n + 28*G.m+14*n+2 := by
  have hp := buildMacroSeeds_cost P.isMacro G.u G.v (fun h => h) G.w
  have hi := buildIndexedSeeds_cost (fun i : Fin n => i)
    (fun i => (buildMacroSeeds P.isMacro G.u G.v (fun h => h) G.w).val
      (P.statePhys (index.symm i)))
  simp only [buildLocalOutgoingStarSeeds, Comp.bind_cost']
  omega

end SSSP.Local
