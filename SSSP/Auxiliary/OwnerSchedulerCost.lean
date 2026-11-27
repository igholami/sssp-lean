import SSSP.Auxiliary.OwnerExtractionCost
import SSSP.Auxiliary.OwnerActivationCounting
import SSSP.Auxiliary.OwnerSchedulerCorrectness
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerActivationEvents_length_le (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    (ownerActivationEvents D cert hmst I).length ≤ 267 * G.n := by
  have h := ownerActivation_ordered_total_le D cert hmst I hc
  simpa only [ownerActivationEvents,List.length_flatMap,List.length_map] using h

theorem ownerDistancesWithIndex_extraction_overhead (I : OwnerSchedulerIndex D cert hmst) :
    (ownerDistancesWithIndex D cert hmst I).cost ≤ (ownerInitialize D cert hmst I).cost +
      (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).cost + 30 * G.n + 2 := by
  have he := ownerExtractAtoms_all_cost D cert hmst I
    (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val (fun _ => ⊤)
  have hn := auxN_le_n D
  change (auxGraph D cert).n ≤ G.n at hn
  simp only [ownerDistancesWithIndex,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,
    Comp.emit_cost,Comp.emit_val]
  omega

/-- Actual cost of the complete owner-distance interpreter, expressed in its
executed controller-history size before the combinatorial lease bound. -/
theorem ownerDistancesWithIndex_cost_trace (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (hc0 : ∀ a, (I.bundle a).onh.c0 ≤ 2) :
    ((ownerDistancesWithIndex D cert hmst I).cost : ℝ) ≤
      136000000 * (treeQueryOverhead : ℝ) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) + 128344 * (G.m : ℝ) +
        50000 * (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).length +
        1620 * (G.n : ℝ) + 2 := by
  obtain ⟨lcuts,ghost,hl,hbudget⟩ := ownerInitialized_scheduler_resource D cert hmst I hc hc0
  have hnonneg := ownerTotalResource_nonneg D cert hmst I
    (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val lcuts ghost hl
  have hact : ((ownerActivationEvents D cert hmst I).length : ℝ) ≤ 267 * (G.n : ℝ) := by
    exact_mod_cast ownerActivationEvents_length_le D cert hmst I hc
  have hm : (I.markerOrder.length : ℝ) ≤ 1056 * (G.n : ℝ) := by
    have hn : I.markerOrder.length ≤ 1056 * G.n := by
      rw [I.markerOrder_perm.length_eq,List.length_finRange]
      exact ownerMarker_count_le D cert hmst I
    exact_mod_cast hn
  have hex : ((ownerDistancesWithIndex D cert hmst I).cost : ℝ) ≤
      ((ownerInitialize D cert hmst I).cost : ℝ) +
        ((ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).cost : ℝ) +
        30 * (G.n : ℝ) + 2 := by exact_mod_cast ownerDistancesWithIndex_extraction_overhead D cert hmst I
  linarith
end SSSP.Auxiliary
