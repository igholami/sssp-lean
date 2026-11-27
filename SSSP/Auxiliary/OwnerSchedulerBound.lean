import SSSP.Auxiliary.OwnerSchedulerCost
import SSSP.Auxiliary.OwnerSchedulerLeaseCount
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The complete actual owner-distance interpreter has linear-times-iterated-
logarithm operation cost. Its hypotheses certify only the supplied static
calendar and the normalization constant of the constructed local hierarchies. -/
theorem ownerDistancesWithIndex_cost_le (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (hc0 : ∀ a, (I.bundle a).onh.c0 ≤ 2) :
    ((ownerDistancesWithIndex D cert hmst I).cost : ℝ) ≤
      200000000 * (treeQueryOverhead : ℝ) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  have htrace := ownerDistancesWithIndex_cost_trace D cert hmst I hc hc0
  have hhistory := ownerMarkers_history_length_le D cert hmst I hc
  have hk : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
  have hn : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast G.n_pos
  have hm : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have ht := tau_ge_two G.n
  have hnt : (G.n : ℝ) ≤ (G.n : ℝ)*tau G.n := by nlinarith
  have hX : 0 ≤ (G.m : ℝ)+(G.n : ℝ)*tau G.n := by positivity
  have hscale := mul_le_mul_of_nonneg_right hk hX
  have hnx : (G.n : ℝ) ≤ (treeQueryOverhead : ℝ)*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by linarith
  have hmx : (G.m : ℝ) ≤ (treeQueryOverhead : ℝ)*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
    have hpos : 0 ≤ (G.n : ℝ)*tau G.n := by positivity
    linarith
  have htwo : (2 : ℝ) ≤ (treeQueryOverhead : ℝ)*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by nlinarith
  nlinarith

end SSSP.Auxiliary
