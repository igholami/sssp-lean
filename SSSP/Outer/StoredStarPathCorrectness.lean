import SSSP.Outer.StoredMacroFreeWeightedWalks
import SSSP.Outer.StoredOuterStarSeedSemantics

/-! Path characterization of the implemented numeric incoming star sweep.
The theorem refers only to the returned numeric graph and state packing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}

noncomputable def storedStarEntry (v : Fin G.n) : Fin data.size :=
  data.index (.ord ((outerRadialParams D cert hmst).inNativeState v))

variable (network : StoredAugmentedNetwork data)
theorem storedForward_project_endpoints
    {i j : Fin data.size} (p : (storedMacroFreeWeightedGraph network).Walk i j)
    (x y : AugState D cert hmst) (hx : data.index.symm i=x) (hy : data.index.symm j=y) :
    ∃q : AugStateWalk D cert hmst x y,q.isMacroFree ∧
      ∀a : WithTop ℝ,0≤a→carryBottleneck p a=max a (q.maxArcLen : WithTop ℝ) := by
  subst x
  subst y
  exact storedMacroFreeWeightedWalk_project network p

set_option maxHeartbeats 1000000 in
theorem storedIncomingStar_eq_of_path_spec
    (seed values : Fin data.size → WithTop ℝ)
    (hn : ∀ i, (0 : WithTop ℝ) ≤ seed i)
    (hoffer : ∀ e h, IsMacroEndpoint (outerRadialParams D cert hmst) e h →
      seed (storedStarEntry (data := data) h) ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ))
    (hattain : ∀ i (d : ℝ), seed i = (d : WithTop ℝ) →
      ∃ e h, IsMacroEndpoint (outerRadialParams D cert hmst) e h ∧
        i = storedStarEntry (data := data) h ∧ (outerPrunedGraph D cert hmst).w e = d)
    (hspec : ∀ v lo, lo ≤ values v ↔
      ∀ s (p : (storedMacroFreeWeightedGraph network).Walk s v), lo ≤ carryBottleneck p (seed s))
    (z : AugState D cert hmst) : values (data.index z) = augI_star D cert hmst z := by
  apply le_antisymm
  · cases hval : augI_star D cert hmst z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e,h,q,hm,hq,hmax⟩ := augI_star_attained D cert hmst hval
      obtain ⟨p,hp⟩ := storedAugMacroFreeWalk_lift network q hq
      have hbound := (hspec (data.index z) (values (data.index z))).mp
        (le_refl _) (storedStarEntry (data := data) h) p
      have hmono := carryBottleneck_mono (G := storedMacroFreeWeightedGraph network) p (hoffer e h hm)
      calc
        values (data.index z) ≤ carryBottleneck p (seed (storedStarEntry (data := data) h)) := hbound
        _ ≤ carryBottleneck p ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := hmono
        _ = (max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen : WithTop ℝ) := by
          simpa only [WithTop.coe_max] using hp _
            (WithTop.coe_le_coe.mpr ((outerPrunedGraph D cert hmst).w_nonneg e))
        _ = (d : WithTop ℝ) := congrArg (fun t : ℝ => (t : WithTop ℝ)) hmax
  · apply (hspec _ _).mpr
    intro s p
    cases hsval : seed s with
    | top =>
      have htop : ∀ {i j} (q : (storedMacroFreeWeightedGraph network).Walk i j), carryBottleneck q ⊤ = ⊤ := by
        intro i j q
        induction q using @WeightedDigraph.Walk.rec (storedMacroFreeWeightedGraph network) with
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
        exact storedForward_project_endpoints network p _ _
          ((data.index).symm_apply_apply _) ((data.index).symm_apply_apply _)
      have hle := augI_star_le_of_walk D cert hmst hm q hq
      erw [hcarry _ hnonneg]
      simpa only [hw, WithTop.coe_max] using hle


end SSSP.Outer
