import SSSP.Outer.StoredMacroFreeReverseWalks
import SSSP.Outer.StoredOuterStarSeedSemantics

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
  (network : StoredAugmentedNetwork data)

theorem storedReverse_project_endpoints
    {i j : Fin (storedReverseMacroFreeWeightedGraph network).k}
    (p : (storedReverseMacroFreeWeightedGraph network).Walk i j)
    (x y : AugState D cert hmst)
    (hx : (data.index).symm j = x)
    (hy : (data.index).symm i = y) :
    ∃ q : AugStateWalk D cert hmst x y,
      q.isMacroFree ∧ ∀ a : WithTop ℝ, 0 ≤ a → carryBottleneck p a = max a (q.maxArcLen : WithTop ℝ) := by
  subst x
  subst y
  exact storedReverseMacroFreeWeightedWalk_project network p

set_option maxHeartbeats 1000000 in
theorem storedOutgoingStar_eq_of_path_spec
    (seed values : Fin data.size → WithTop ℝ)
    (hn : ∀ i, (0 : WithTop ℝ) ≤ seed i)
    (hoffer : ∀ e y, IsMacroEndpoint (outerRadialParams D cert hmst) e
      ((outerRadialParams D cert hmst).statePhys y) →
      seed (data.index (.ord y)) ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ))
    (hattain : ∀ i (d : ℝ), seed i = (d : WithTop ℝ) →
      ∃ y e, i = data.index (.ord y) ∧
        IsMacroEndpoint (outerRadialParams D cert hmst) e ((outerRadialParams D cert hmst).statePhys y) ∧
        (outerPrunedGraph D cert hmst).w e = d)
    (hspec : ∀ v lo, lo ≤ values v ↔
      ∀ s (p : (storedReverseMacroFreeWeightedGraph network).Walk s v), lo ≤ carryBottleneck p (seed s))
    (z : AugState D cert hmst) : values (data.index z) = augO_star D cert hmst z := by
  apply le_antisymm
  · cases hval : augO_star D cert hmst z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e,y,q,hm,hq,hmax⟩ := augO_star_attained D cert hmst hval
      obtain ⟨p,hp⟩ := storedAugMacroFreeWalk_reverse_lift network q hq
      have hbound := (hspec (data.index z) (values (data.index z))).mp
        (le_refl _) (data.index (.ord y)) p
      have hmono := carryBottleneck_mono (G := storedReverseMacroFreeWeightedGraph network) p (hoffer e y hm)
      calc
        values (data.index z) ≤ carryBottleneck p (seed (data.index (.ord y))) := hbound
        _ ≤ carryBottleneck p ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := hmono
        _ = (max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen : WithTop ℝ) := by
          simpa only [WithTop.coe_max] using hp _
            (WithTop.coe_le_coe.mpr ((outerPrunedGraph D cert hmst).w_nonneg e))
        _ = (d : WithTop ℝ) := congrArg (fun t : ℝ => (t : WithTop ℝ)) hmax
  · apply (hspec _ _).mpr
    intro s p
    cases hsval : seed s with
    | top =>
      have htop : ∀ {i j} (q : (storedReverseMacroFreeWeightedGraph network).Walk i j), carryBottleneck q ⊤ = ⊤ := by
        intro i j q
        induction q using @WeightedDigraph.Walk.rec (storedReverseMacroFreeWeightedGraph network) with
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
        exact storedReverse_project_endpoints network p _ _
          ((data.index).symm_apply_apply _) ((data.index).symm_apply_apply _)
      have hle := augO_star_le_of_walk D cert hmst hm q hq
      erw [hcarry _ hnonneg]
      simpa only [hw, WithTop.coe_max] using hle


end SSSP.Outer
