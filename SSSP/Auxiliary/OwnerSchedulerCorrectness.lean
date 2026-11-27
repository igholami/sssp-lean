import SSSP.Auxiliary.OwnerEventSemantics
import SSSP.Auxiliary.OwnerExactExtraction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

set_option maxHeartbeats 0 in
theorem ownerRunActivationEvents_from_initial (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (hs : OwnerActivationSequence D cert hmst I events) :
    let final := ownerRunActivationEvents D cert hmst I events (ownerInitialize D cert hmst I).val
    OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] final ∧
      OwnerProcessedExact D cert hmst I events final := by
  have hempty : OwnerProcessedExact D cert hmst I [] (ownerInitialize D cert hmst I).val := by
    intro m cell h
    cases h
  cases hevents : events with
  | nil => exact ⟨ownerInitialize_labelsFeasible D cert hmst I,hempty⟩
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
    exact ownerRunActivationEvents_semantic D cert hmst I hc ((m,cell)::rest) (hevents ▸ hs)
      ((m,cell)::rest) [] (by simp) m (fun _ => True) (fun _ => 0) (ownerInitialize D cert hmst I).val
      ht (ownerClockHistory_nil D cert hmst I) (ownerInitialize_activePartition D cert hmst I)
      (ownerInitialize_familyStateInv D cert hmst I) hempty horder

/-- Every physical nonroot target is emitted exactly by the actual persistent
owner scheduler driven by its certified canonical activation arrays. -/
theorem ownerRunMarkers_correct (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    let final := (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val
    OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] final ∧
      ∀ v, v ≠ auxRoot D cert → OwnerPhysicalEmitted D cert hmst I final v := by
  have hs := ownerActivationEvents_sequence D cert hmst I hc
  have hr := ownerRunActivationEvents_from_initial D cert hmst I hc (ownerActivationEvents D cert hmst I) hs
  rw [ownerRunMarkers_events]
  exact ⟨hr.1,ownerProcessedExact_all D cert hmst I hc (ownerActivationEvents D cert hmst I) hs _ hr.2⟩

/-- Correctness of the executable owner-distance interpreter. The activation
certificate concerns only the supplied finite preprocessing arrays. -/
theorem ownerDistancesWithIndex_correct (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    (ownerDistancesWithIndex D cert hmst I).val = fun v => (J_aux D cert v : WithTop ℝ) := by
  have h := ownerRunMarkers_correct D cert hmst I hc
  exact ownerDistancesWithIndex_exact_of_final D cert hmst I h.1 h.2
end SSSP.Auxiliary
