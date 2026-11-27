import SSSP.Auxiliary.OwnerActivationConstructionCorrectness
import SSSP.Auxiliary.OwnerActivationCounting
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem buildOwnerActivations_total (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) :
    (∑ m : Fin I.M, ((buildOwnerActivations D cert hmst I A).val m).length) =
      ((List.finRange I.F).flatMap (ownerFamilyActivationRecords D cert hmst I A)).length := by
  have h := buildActivationBuckets_total (buildOwnerActivationRecords D cert hmst I A (List.finRange I.F)).val
  simpa only [buildOwnerActivations,Comp.bind_val',buildOwnerActivationRecords_val] using h

theorem buildOwnerActivationRecords_total_le (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) :
    ((List.finRange I.F).flatMap (ownerFamilyActivationRecords D cert hmst I A)).length ≤ 267 * G.n := by
  have h := ownerActivation_total_le D cert hmst (ownerIndexWithBuiltActivations D cert hmst I A)
    (ownerIndexWithBuiltActivations_certificate D cert hmst I A)
  change (∑ m : Fin I.M, ((buildOwnerActivations D cert hmst I A).val m).length) ≤ 267 * G.n at h
  rwa [buildOwnerActivations_total] at h

theorem buildOwnerActivations_cost (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) :
    (buildOwnerActivations D cert hmst I A).cost ≤ 3196 * G.n := by
  have hrecords := buildOwnerActivationRecords_cost D cert hmst I A (List.finRange I.F)
  have htotal := buildOwnerActivationRecords_total_le D cert hmst I A
  have hM := ownerMarker_count_le D cert hmst I
  have hF := (ownerIndex_F_le D cert hmst I).trans (ownerIndex_A_le D cert hmst I)
  simp only [buildOwnerActivations,Comp.bind_cost',buildActivationBuckets_cost,buildOwnerActivationRecords_val]
  rw [List.length_finRange] at hrecords
  omega
end SSSP.Auxiliary
