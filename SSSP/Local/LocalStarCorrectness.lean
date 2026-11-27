import SSSP.Local.LocalStarConstruction

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P))
  (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
include harcs

theorem local_forward_project_endpoints
    {i j : Fin n} (p : (radialMacroFreeGraph P index arcs).Walk i j)
    (x y : StateVertex P) (hx : index.symm i = x) (hy : index.symm j = y) :
    ∃ q : P.StateWalk x y, q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a →
      carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
  subst x
  subst y
  exact radialMacroFreeWalk_project P index arcs harcs p

theorem local_reverse_project_endpoints
    {i j : Fin n} (p : (radialReverseMacroFreeGraph P index arcs).Walk i j)
    (x y : StateVertex P) (hx : index.symm j = x) (hy : index.symm i = y) :
    ∃ q : P.StateWalk x y, q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a →
      carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
  subst x
  subst y
  exact radialReverseMacroFreeWalk_project P index arcs harcs p

set_option maxHeartbeats 1000000 in
theorem localIncomingStar_eq_of_path_spec
    (seed values : Fin n → WithTop ℝ)
    (hn : ∀ i, (0 : WithTop ℝ) ≤ seed i)
    (hoffer : ∀ e h, IsMacroEndpoint P e h →
      seed (index (P.inNativeState h)) ≤ (G.w e : WithTop ℝ))
    (hattain : ∀ i (d : ℝ), seed i = (d : WithTop ℝ) →
      ∃ e h, IsMacroEndpoint P e h ∧
        i = index (P.inNativeState h) ∧ G.w e = d)
    (hspec : ∀ v lo, lo ≤ values v ↔
      ∀ s (p : (radialMacroFreeGraph P index arcs).Walk s v), lo ≤ carryBottleneck p (seed s))
    (z : StateVertex P) : values (index z) = I_star P z := by
  apply le_antisymm
  · cases hval : I_star P z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e,h,q,hm,hq,hmax⟩ := I_star_attained P hval
      obtain ⟨p,hp⟩ := radialMacroFreeWalk_lift P index arcs harcs q hq
      have hbound := (hspec (index z) (values (index z))).mp
        (le_refl _) (index (P.inNativeState h)) p
      have hmono := carryBottleneck_mono (G := radialMacroFreeGraph P index arcs) p (hoffer e h hm)
      calc
        values (index z) ≤ carryBottleneck p (seed (index (P.inNativeState h))) := hbound
        _ ≤ carryBottleneck p (G.w e : WithTop ℝ) := hmono
        _ = (max (G.w e) q.maxArcLen : WithTop ℝ) := by
          simpa only [WithTop.coe_max] using hp _
            (WithTop.coe_le_coe.mpr (G.w_nonneg e))
        _ = (d : WithTop ℝ) := congrArg (fun t : ℝ => (t : WithTop ℝ)) hmax
  · apply (hspec _ _).mpr
    intro s p
    cases hsval : seed s with
    | top =>
      have htop : ∀ {i j} (q : (radialMacroFreeGraph P index arcs).Walk i j), carryBottleneck q ⊤ = ⊤ := by
        intro i j q
        induction q using @WeightedDigraph.Walk.rec (radialMacroFreeGraph P index arcs) with
        | nil => rfl
        | cons w h rest ih => simpa only [carryBottleneck, max_top_left] using ih
      erw [htop p]
      exact le_top
    | coe d =>
      obtain ⟨e,h,hm,hs,hw⟩ := hattain s d hsval
      have hnonneg : (0 : WithTop ℝ) ≤ (d : WithTop ℝ) := by simpa only [hsval] using hn s
      subst s
      obtain ⟨q,hq,hcarry⟩ : ∃ q : P.StateWalk
          (P.inNativeState h) z,
          q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a →
            carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
        exact local_forward_project_endpoints P index arcs harcs p _ _
          ((index).symm_apply_apply _) ((index).symm_apply_apply _)
      have hle := I_star_le_of_walk P hm q hq
      erw [hcarry _ hnonneg]
      simpa only [hw, WithTop.coe_max] using hle

set_option maxHeartbeats 1000000 in
theorem localOutgoingStar_eq_of_path_spec
    (seed values : Fin n → WithTop ℝ)
    (hn : ∀ i, (0 : WithTop ℝ) ≤ seed i)
    (hoffer : ∀ e y, IsMacroEndpoint P e
      (P.statePhys y) →
      seed (index y) ≤ (G.w e : WithTop ℝ))
    (hattain : ∀ i (d : ℝ), seed i = (d : WithTop ℝ) →
      ∃ y e, i = index y ∧
        IsMacroEndpoint P e (P.statePhys y) ∧
        G.w e = d)
    (hspec : ∀ v lo, lo ≤ values v ↔
      ∀ s (p : (radialReverseMacroFreeGraph P index arcs).Walk s v), lo ≤ carryBottleneck p (seed s))
    (z : StateVertex P) : values (index z) = O_star P z := by
  apply le_antisymm
  · cases hval : O_star P z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e,y,q,hm,hq,hmax⟩ := O_star_attained P hval
      obtain ⟨p,hp⟩ := radialMacroFreeWalk_reverse_lift P index arcs harcs q hq
      have hbound := (hspec (index z) (values (index z))).mp
        (le_refl _) (index y) p
      have hmono := carryBottleneck_mono (G := radialReverseMacroFreeGraph P index arcs) p (hoffer e y hm)
      calc
        values (index z) ≤ carryBottleneck p (seed (index y)) := hbound
        _ ≤ carryBottleneck p (G.w e : WithTop ℝ) := hmono
        _ = (max (G.w e) q.maxArcLen : WithTop ℝ) := by
          simpa only [WithTop.coe_max] using hp _
            (WithTop.coe_le_coe.mpr (G.w_nonneg e))
        _ = (d : WithTop ℝ) := congrArg (fun t : ℝ => (t : WithTop ℝ)) hmax
  · apply (hspec _ _).mpr
    intro s p
    cases hsval : seed s with
    | top =>
      have htop : ∀ {i j} (q : (radialReverseMacroFreeGraph P index arcs).Walk i j), carryBottleneck q ⊤ = ⊤ := by
        intro i j q
        induction q using @WeightedDigraph.Walk.rec (radialReverseMacroFreeGraph P index arcs) with
        | nil => rfl
        | cons w h rest ih => simpa only [carryBottleneck, max_top_left] using ih
      erw [htop p]
      exact le_top
    | coe d =>
      obtain ⟨y,e,hs,hm,hw⟩ := hattain s d hsval
      have hnonneg : (0 : WithTop ℝ) ≤ (d : WithTop ℝ) := by simpa only [hsval] using hn s
      subst s
      obtain ⟨q,hq,hcarry⟩ : ∃ q : P.StateWalk z y,
          q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a →
            carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
        exact local_reverse_project_endpoints P index arcs harcs p _ _
          ((index).symm_apply_apply _) ((index).symm_apply_apply _)
      have hle := O_star_le_of_walk P hm q hq
      erw [hcarry _ hnonneg]
      simpa only [hw, WithTop.coe_max] using hle


variable (block : StateVertex P → Fin P.numBlocks) (hblock : ∀ z, block z = P.blockOf z)
  (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)

set_option maxHeartbeats 1000000 in
 theorem buildLocalIncomingStarValues_correct (z : StateVertex P) :
    (buildLocalIncomingStarValues P index block hblock arcs harcs trees htrees).val (index z) = I_star P z :=
  localIncomingStar_eq_of_path_spec P index arcs harcs _ _ (localIncomingStarSeeds_nonneg P index)
    (localIncomingStarSeeds_offer P index) (localIncomingStarSeeds_attained P index)
    (buildLocalIncomingStarValues_spec P index block hblock arcs harcs trees htrees) z

set_option maxHeartbeats 1000000 in
 theorem buildLocalOutgoingStarValues_correct (z : StateVertex P) :
    (buildLocalOutgoingStarValues P index block hblock arcs harcs trees htrees).val (index z) = O_star P z :=
  localOutgoingStar_eq_of_path_spec P index arcs harcs _ _ (localOutgoingStarSeeds_nonneg P index)
    (localOutgoingStarSeeds_offer P index) (localOutgoingStarSeeds_attained P index)
    (buildLocalOutgoingStarValues_spec P index block hblock arcs harcs trees htrees) z

end SSSP.Local
