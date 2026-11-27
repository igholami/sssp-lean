import SSSP.Auxiliary.OwnerEventCost
import SSSP.Auxiliary.OwnerExactExtraction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

set_option maxHeartbeats 0 in
theorem ownerRunActivationEvents_from_initial_resource (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (hs : OwnerActivationSequence D cert hmst I events)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (hl : OwnerLocalCostInv D cert hmst I (ownerInitialize D cert hmst I).val lcuts ghost)
    (hr : OwnerClipReadyFor D cert hmst I (fun _ => True) (fun _ => 0) (ownerInitialize D cert hmst I).val ghost)
    (hu : OwnerUnregisteredUnclipped D cert hmst I (ownerInitialize D cert hmst I).val ghost) :
    let final := ownerRunActivationEvents D cert hmst I events (ownerInitialize D cert hmst I).val
    ∃ lcuts' ghost', OwnerLocalCostInv D cert hmst I final lcuts' ghost' ∧
      OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] final ∧
      OwnerProcessedExact D cert hmst I events final ∧
      (ownerActivationEventsCost D cert hmst I events (ownerInitialize D cert hmst I).val : ℝ) +
          ownerTotalResource D cert hmst I final ghost' ≤
        ownerTotalResource D cert hmst I (ownerInitialize D cert hmst I).val ghost +
          50000 * (ownerActivationEventsHistory D cert hmst I events (ownerInitialize D cert hmst I).val).length +
          2 * (events.length : ℝ) := by
  have hempty : OwnerProcessedExact D cert hmst I [] (ownerInitialize D cert hmst I).val := by
    intro m cell h
    cases h
  cases hevents : events with
  | nil =>
    refine ⟨lcuts,ghost,hl,ownerInitialize_labelsFeasible D cert hmst I,hempty,?_⟩
    simp only [ownerActivationEventsCost,ownerRunActivationEvents,ownerActivationEventsHistory,List.length_nil,Nat.cast_zero,
      mul_zero,add_zero,zero_add,le_refl]
  | cons event rest =>
    rcases event with ⟨m,cell⟩
    have hbefore := ownerProcessedExact_before_event D cert hmst I hc ((m,cell)::rest)
      (hevents ▸ hs) [] rest m cell (by simp) (ownerInitialize D cert hmst I).val hempty
    have ht := ownerInitialize_temporal_of_before D cert hmst I m hbefore
    have horder : ∀ n other, (n,other) ∈ (m,cell)::rest → I.markerOrder.idxOf m ≤ I.markerOrder.idxOf n := by
      intro n other hn
      rcases List.mem_cons.mp hn with heq | hn
      · cases heq
        exact le_refl _
      · have hp := List.pairwise_cons.mp (hevents ▸ hs.ordered)
        rcases hp.1 _ hn with h | h
        · exact h.le
        · cases h.1
          exact le_refl _
    exact ownerRunActivationEvents_semantic_cost D cert hmst I hc ((m,cell)::rest) (hevents ▸ hs)
      ((m,cell)::rest) [] (by simp) m (fun _ => True) (fun _ => 0) (ownerInitialize D cert hmst I).val
      ht (ownerClockHistory_nil D cert hmst I) (ownerInitialize_activePartition D cert hmst I)
      (ownerInitialize_familyStateInv D cert hmst I) hempty horder lcuts ghost hl hr hu


theorem ownerRunMarkers_resource (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (hl : OwnerLocalCostInv D cert hmst I (ownerInitialize D cert hmst I).val lcuts ghost)
    (hr : OwnerClipReadyFor D cert hmst I (fun _ => True) (fun _ => 0) (ownerInitialize D cert hmst I).val ghost)
    (hu : OwnerUnregisteredUnclipped D cert hmst I (ownerInitialize D cert hmst I).val ghost) :
    let final := (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val
    ∃ lcuts' ghost', OwnerLocalCostInv D cert hmst I final lcuts' ghost' ∧
      ((ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).cost : ℝ) +
          ownerTotalResource D cert hmst I final ghost' ≤
        ownerTotalResource D cert hmst I (ownerInitialize D cert hmst I).val ghost +
          50000 * (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).length +
          2 * ((ownerActivationEvents D cert hmst I).length : ℝ) + (I.markerOrder.length : ℝ) := by
  obtain ⟨lcuts',ghost',hl',hfeas',hp',hcost⟩ := ownerRunActivationEvents_from_initial_resource D cert hmst I hc
    (ownerActivationEvents D cert hmst I) (ownerActivationEvents_sequence D cert hmst I hc) lcuts ghost hl hr hu
  refine ⟨lcuts',ghost',?_,?_⟩
  · rw [ownerRunMarkers_events]
    exact hl'
  · rw [ownerRunMarkers_events,ownerRunMarkers_events_cost,ownerMarkers_events_history]
    dsimp only [ownerActivationEvents] at hcost ⊢
    push_cast
    linarith

/-- Actual initialization and every real scheduler operation telescope against
one persistent local ghost vector and one finite outside-exit resource. -/
theorem ownerInitialized_scheduler_resource (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (hc0 : ∀ a, (I.bundle a).onh.c0 ≤ 2) :
    let final := (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val
    ∃ lcuts ghost, OwnerLocalCostInv D cert hmst I final lcuts ghost ∧
      ((ownerInitialize D cert hmst I).cost : ℝ) +
        ((ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).cost : ℝ) +
          ownerTotalResource D cert hmst I final ghost ≤
        136000000 * (treeQueryOverhead : ℝ) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) + 128344 * (G.m : ℝ) +
          50000 * (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).length +
          2 * ((ownerActivationEvents D cert hmst I).length : ℝ) + (I.markerOrder.length : ℝ) := by
  obtain ⟨lcuts,fcuts,hl,hf,hinit⟩ := ownerInitialize_amortized_cost D cert hmst I hc0
  have hclip := ownerInitialize_costClipReady D cert hmst I
  obtain ⟨lcuts',ghost',hl',hrun⟩ := ownerRunMarkers_resource D cert hmst I hc lcuts (ownerZeroGhosts D cert hmst I)
    hl hclip.1 hclip.2
  have he := ownerExitResource_le D cert hmst I (ownerInitialize D cert hmst I).val
  refine ⟨lcuts',ghost',hl',?_⟩
  have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
  have htau := tau_ge_two G.n
  have hn : 0 ≤ (G.m : ℝ) + (G.n : ℝ) * tau G.n := by positivity
  have hscale : 136000000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) ≤
      136000000 * (treeQueryOverhead : ℝ) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by nlinarith
  dsimp only [ownerTotalResource] at hrun ⊢
  linarith

end SSSP.Auxiliary
