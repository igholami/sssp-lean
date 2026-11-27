import SSSP.Auxiliary.OwnerEventLeaseCount
import SSSP.Auxiliary.OwnerCursorEventCount
import SSSP.Auxiliary.OwnerSchedulerCorrectness
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerRunActivationEvents_from_initial_leases (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (hs : OwnerActivationSequence D cert hmst I events) :
    let final := ownerRunActivationEvents D cert hmst I events (ownerInitialize D cert hmst I).val
    ∃ rows' clock', OwnerLeaseAnnotations D cert hmst I final rows' ∧
      (ownerHistoryWork D cert hmst (ownerActivationEventsHistory D cert hmst I events (ownerInitialize D cert hmst I).val) : ℝ) +
        ownerGlobalLeasePotential D cert hmst I rows' clock' ≤
      ownerGlobalLeasePotential D cert hmst I (ownerInitialLeaseRows D cert hmst I) (fun _ => 0) +
        ownerHistoryRegistrationWeight D cert hmst I (ownerLeaseBirthWeight D cert hmst I)
          (ownerActivationEventsHistory D cert hmst I events (ownerInitialize D cert hmst I).val) := by
  have hempty : OwnerProcessedExact D cert hmst I [] (ownerInitialize D cert hmst I).val := by
    intro m cell h
    cases h
  cases hevents : events with
  | nil =>
    refine ⟨ownerInitialLeaseRows D cert hmst I,(fun _ => 0),ownerInitialLeaseRows_valid D cert hmst I,?_⟩
    simp only [ownerActivationEventsHistory,ownerHistoryWork,ownerHistoryRegistrationWeight,
      Nat.cast_zero,zero_add,add_zero,le_refl]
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
    exact ownerRunActivationEvents_lease_count D cert hmst I hc ((m,cell)::rest) (hevents ▸ hs)
      ((m,cell)::rest) [] (by simp) m (fun _ => True) (fun _ => 0) (ownerInitialize D cert hmst I).val
      ht (ownerClockHistory_nil D cert hmst I) (ownerInitialize_activePartition D cert hmst I)
      (ownerInitialize_familyStateInv D cert hmst I) hempty horder (ownerInitialLeaseRows D cert hmst I)
      (ownerInitialLeaseRows_valid D cert hmst I)

/-- The actual persistent scheduler executes only linearly many genuine
family queries and local visits. No event-count hypothesis is supplied. -/
theorem ownerMarkers_history_work_le (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    (ownerHistoryWork D cert hmst
      (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val) : ℝ) ≤
      794 * (G.n : ℝ) := by
  obtain ⟨rows',clock',hann,hcount⟩ := ownerRunActivationEvents_from_initial_leases D cert hmst I hc
    (ownerActivationEvents D cert hmst I) (ownerActivationEvents_sequence D cert hmst I hc)
  have he : ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val =
      ownerActivationEventsHistory D cert hmst I (ownerActivationEvents D cert hmst I) (ownerInitialize D cert hmst I).val := by
    exact ownerMarkers_events_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val
  rw [← he] at hcount
  have hinit := ownerInitialLeaseRows_potential D cert hmst I
  have hnn := ownerGlobalLeasePotential_nonneg D cert hmst I rows' clock'
  have hreg : ownerHistoryRegistrationWeight D cert hmst I (ownerLeaseBirthWeight D cert hmst I)
      (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val) ≤ 526 * (G.n : ℝ) :=
    ownerDistances_registration_lease_budget D cert hmst I
  linarith

/-- The entire real controller history also includes at most one registration
per atom. The bound applies to the actual initialized marker interpreter. -/
theorem ownerMarkers_history_length_le (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    ((ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).length : ℝ) ≤
      795 * (G.n : ℝ) := by
  let history := ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val
  have hw := ownerMarkers_history_work_le D cert hmst I hc
  have hr : ((ownerHistoryRegistrations D cert hmst I history).length : ℝ) ≤ (G.n : ℝ) := by
    exact_mod_cast ownerDistances_registration_count_le D cert hmst I
  have he : (history.length : ℝ) = (ownerHistoryWork D cert hmst history : ℝ) +
      ((ownerHistoryRegistrations D cert hmst I history).length : ℝ) := by
    exact_mod_cast ownerHistory_length D cert hmst I history
  dsimp only [history] at hr he
  linarith

end SSSP.Auxiliary
