import SSSP.Outer.StarSweepConstruction

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem forward_project_endpoints
    {i j : Fin (macroFreeWeightedGraph D cert hmst).k}
    (p : (macroFreeWeightedGraph D cert hmst).Walk i j)
    (x y : AugState D cert hmst)
    (hx : (outerStateEquiv D cert hmst).symm i = x)
    (hy : (outerStateEquiv D cert hmst).symm j = y) :
    ∃ q : AugStateWalk D cert hmst x y,
      q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a → carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
  subst x
  subst y
  exact macroFreeWeightedWalk_project D cert hmst p

theorem reverse_project_endpoints
    {i j : Fin (reverseMacroFreeWeightedGraph D cert hmst).k}
    (p : (reverseMacroFreeWeightedGraph D cert hmst).Walk i j)
    (x y : AugState D cert hmst)
    (hx : (outerStateEquiv D cert hmst).symm j = x)
    (hy : (outerStateEquiv D cert hmst).symm i = y) :
    ∃ q : AugStateWalk D cert hmst x y,
      q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a → carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
  subst x
  subst y
  exact reverseMacroFreeWeightedWalk_project D cert hmst p

set_option maxHeartbeats 1000000 in
theorem incomingStar_eq_of_path_spec
    (seed values : Fin (Fintype.card (AugState D cert hmst)) → WithTop ℝ)
    (hn : ∀ i, (0 : WithTop ℝ) ≤ seed i)
    (hoffer : ∀ e h, IsMacroEndpoint (outerRadialParams D cert hmst) e h →
      seed (starEntry D cert hmst h) ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ))
    (hattain : ∀ i (d : ℝ), seed i = (d : WithTop ℝ) →
      ∃ e h, IsMacroEndpoint (outerRadialParams D cert hmst) e h ∧
        i = starEntry D cert hmst h ∧ (outerPrunedGraph D cert hmst).w e = d)
    (hspec : ∀ v lo, lo ≤ values v ↔
      ∀ s (p : (macroFreeWeightedGraph D cert hmst).Walk s v), lo ≤ carryBottleneck p (seed s))
    (z : AugState D cert hmst) : values (outerStateEquiv D cert hmst z) = augI_star D cert hmst z := by
  apply le_antisymm
  · cases hval : augI_star D cert hmst z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e,h,q,hm,hq,hmax⟩ := augI_star_attained D cert hmst hval
      obtain ⟨p,hp⟩ := augMacroFreeWalk_lift D cert hmst q hq
      have hbound := (hspec (outerStateEquiv D cert hmst z) (values (outerStateEquiv D cert hmst z))).mp
        (le_refl _) (starEntry D cert hmst h) p
      have hmono := carryBottleneck_mono (G := macroFreeWeightedGraph D cert hmst) p (hoffer e h hm)
      calc
        values (outerStateEquiv D cert hmst z) ≤ carryBottleneck p (seed (starEntry D cert hmst h)) := hbound
        _ ≤ carryBottleneck p ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := hmono
        _ = (max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen : WithTop ℝ) := by
          simpa only [WithTop.coe_max] using hp _
            (WithTop.coe_le_coe.mpr ((outerPrunedGraph D cert hmst).w_nonneg e))
        _ = (d : WithTop ℝ) := congrArg (fun t : ℝ => (t : WithTop ℝ)) hmax
  · apply (hspec _ _).mpr
    intro s p
    cases hsval : seed s with
    | top =>
      have htop : ∀ {i j} (q : (macroFreeWeightedGraph D cert hmst).Walk i j), carryBottleneck q ⊤ = ⊤ := by
        intro i j q
        induction q using @WeightedDigraph.Walk.rec (macroFreeWeightedGraph D cert hmst) with
        | nil => rfl
        | cons w h rest ih => simpa only [carryBottleneck, max_top_left] using ih
      erw [htop p]
      exact le_top
    | coe d =>
      obtain ⟨e,h,hm,hs,hw⟩ := hattain s d hsval
      have hnonneg : (0 : WithTop ℝ) ≤ (d : WithTop ℝ) := by simpa only [hsval] using hn s
      subst s
      obtain ⟨q,hq,hcarry⟩ : ∃ q : AugStateWalk D cert hmst
          (.ord ((outerRadialParams D cert hmst).inNativeState h)) z,
          q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a →
            carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
        exact forward_project_endpoints D cert hmst p _ _
          ((outerStateEquiv D cert hmst).symm_apply_apply _) ((outerStateEquiv D cert hmst).symm_apply_apply _)
      have hle := augI_star_le_of_walk D cert hmst hm q hq
      erw [hcarry _ hnonneg]
      simpa only [hw, WithTop.coe_max] using hle

set_option maxHeartbeats 1000000 in
theorem outgoingStar_eq_of_path_spec
    (seed values : Fin (Fintype.card (AugState D cert hmst)) → WithTop ℝ)
    (hn : ∀ i, (0 : WithTop ℝ) ≤ seed i)
    (hoffer : ∀ e y, IsMacroEndpoint (outerRadialParams D cert hmst) e
      ((outerRadialParams D cert hmst).statePhys y) →
      seed (outerStateEquiv D cert hmst (.ord y)) ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ))
    (hattain : ∀ i (d : ℝ), seed i = (d : WithTop ℝ) →
      ∃ y e, i = outerStateEquiv D cert hmst (.ord y) ∧
        IsMacroEndpoint (outerRadialParams D cert hmst) e ((outerRadialParams D cert hmst).statePhys y) ∧
        (outerPrunedGraph D cert hmst).w e = d)
    (hspec : ∀ v lo, lo ≤ values v ↔
      ∀ s (p : (reverseMacroFreeWeightedGraph D cert hmst).Walk s v), lo ≤ carryBottleneck p (seed s))
    (z : AugState D cert hmst) : values (outerStateEquiv D cert hmst z) = augO_star D cert hmst z := by
  apply le_antisymm
  · cases hval : augO_star D cert hmst z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e,y,q,hm,hq,hmax⟩ := augO_star_attained D cert hmst hval
      obtain ⟨p,hp⟩ := augMacroFreeWalk_reverse_lift D cert hmst q hq
      have hbound := (hspec (outerStateEquiv D cert hmst z) (values (outerStateEquiv D cert hmst z))).mp
        (le_refl _) (outerStateEquiv D cert hmst (.ord y)) p
      have hmono := carryBottleneck_mono (G := reverseMacroFreeWeightedGraph D cert hmst) p (hoffer e y hm)
      calc
        values (outerStateEquiv D cert hmst z) ≤ carryBottleneck p (seed (outerStateEquiv D cert hmst (.ord y))) := hbound
        _ ≤ carryBottleneck p ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := hmono
        _ = (max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen : WithTop ℝ) := by
          simpa only [WithTop.coe_max] using hp _
            (WithTop.coe_le_coe.mpr ((outerPrunedGraph D cert hmst).w_nonneg e))
        _ = (d : WithTop ℝ) := congrArg (fun t : ℝ => (t : WithTop ℝ)) hmax
  · apply (hspec _ _).mpr
    intro s p
    cases hsval : seed s with
    | top =>
      have htop : ∀ {i j} (q : (reverseMacroFreeWeightedGraph D cert hmst).Walk i j), carryBottleneck q ⊤ = ⊤ := by
        intro i j q
        induction q using @WeightedDigraph.Walk.rec (reverseMacroFreeWeightedGraph D cert hmst) with
        | nil => rfl
        | cons w h rest ih => simpa only [carryBottleneck, max_top_left] using ih
      erw [htop p]
      exact le_top
    | coe d =>
      obtain ⟨y,e,hs,hm,hw⟩ := hattain s d hsval
      have hnonneg : (0 : WithTop ℝ) ≤ (d : WithTop ℝ) := by simpa only [hsval] using hn s
      subst s
      obtain ⟨q,hq,hcarry⟩ : ∃ q : AugStateWalk D cert hmst z (.ord y),
          q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a →
            carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
        exact reverse_project_endpoints D cert hmst p _ _
          ((outerStateEquiv D cert hmst).symm_apply_apply _) ((outerStateEquiv D cert hmst).symm_apply_apply _)
      have hle := augO_star_le_of_walk D cert hmst hm q hq
      erw [hcarry _ hnonneg]
      simpa only [hw, WithTop.coe_max] using hle

set_option maxHeartbeats 1000000 in
theorem buildIncomingStarValues_correct
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) (z : AugState D cert hmst) :
    (buildIncomingStarValues D cert hmst trees htrees).val (outerStateEquiv D cert hmst z) = augI_star D cert hmst z :=
  incomingStar_eq_of_path_spec D cert hmst _ _ (incomingStarSeeds_nonneg D cert hmst)
    (incomingStarSeeds_offer D cert hmst) (incomingStarSeeds_attained D cert hmst)
    (buildIncomingStarValues_spec D cert hmst trees htrees) z

set_option maxHeartbeats 1000000 in
theorem buildOutgoingStarValues_correct
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) (z : AugState D cert hmst) :
    (buildOutgoingStarValues D cert hmst trees htrees).val (outerStateEquiv D cert hmst z) = augO_star D cert hmst z :=
  outgoingStar_eq_of_path_spec D cert hmst _ _ (outgoingStarSeeds_nonneg D cert hmst)
    (outgoingStarSeeds_offer D cert hmst) (outgoingStarSeeds_attained D cert hmst)
    (buildOutgoingStarValues_spec D cert hmst trees htrees) z

end SSSP.Outer
