import SSSP.Routing.PrunedDijkstra

/-! Typed views consume a returned weight cache and share its incidence arrays.
They perform only erased index conversions, never another scaling run. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def storedScaledRoutingWeights (Q actual : Multigraph) (size : actual.m=Q.m) : Fin Q.m → ℝ :=
  fun e =>actual.w (Fin.cast size.symm e)

theorem storedScaledRoutingWeights_nonneg (Q actual : Multigraph) (size : actual.m=Q.m) :
    ∀e,0≤storedScaledRoutingWeights Q actual size e :=
  fun e =>actual.w_nonneg (Fin.cast size.symm e)

noncomputable abbrev storedScaledRoutingGraph (Q actual : Multigraph) (size : actual.m=Q.m) : Multigraph :=
  {Q with w := storedScaledRoutingWeights Q actual size
          w_nonneg := storedScaledRoutingWeights_nonneg Q actual size}

 theorem storedScaledRoutingWeights_reference (Q : Multigraph) (k : ℕ) :
    storedScaledRoutingWeights Q (scaleGraphPow2 Q k).val rfl=(fun e =>(2:ℝ)^k*Q.w e) := by
  change (fun e : Fin Q.m =>(scaleRoutingWeights Q k Q.m (le_refl _) (fun _=>0)).val e)=_
  funext e
  rw [scaleRoutingWeights_val]
  exact if_pos e.isLt

 theorem storedScaledRoutingGraph_actual (Q : Multigraph) (k : ℕ) :
    storedScaledRoutingGraph Q (scaleGraphPow2 Q k).val rfl=(scaleGraphPow2 Q k).val := rfl

 theorem storedScaledRoutingGraph_reference (Q : Multigraph) (k : ℕ) :
    storedScaledRoutingGraph Q (scaleGraphPow2 Q k).val rfl=scaleGraphPow2Val Q k :=
  scaleGraphPow2_val Q k

/-- Transport through a fixed graph frame without abstracting its dimensions. -/
theorem fixedRoutingWeightFrame_congr {α : Type} {Q : Multigraph}
    (run : (weights : Fin Q.m → ℝ) → (∀e,0≤weights e) → α)
    {left right : Fin Q.m → ℝ} (leftNonneg : ∀e,0≤left e) (rightNonneg : ∀e,0≤right e)
    (weightsEqual : left=right) : run left leftNonneg=run right rightNonneg := by
  subst right
  rfl
end SSSP.Routing
