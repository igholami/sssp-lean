import SSSP.Auxiliary.OwnerActivePartition
import SSSP.Auxiliary.OwnerProcessedExact
import SSSP.Auxiliary.OwnerTemporalInitialization
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Proof-side flattening of the actual nested marker/activation interpreter. -/
noncomputable def ownerRunActivationEvents (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.M × OwnerFamilyActivation I.F) → OwnerSchedulerState D cert hmst I →
      OwnerSchedulerState D cert hmst I
  | [], st => st
  | (_,cell) :: rest, st => ownerRunActivationEvents I rest (ownerRunActivation D cert hmst I cell st).val

theorem ownerRunActivationEvents_append (I : OwnerSchedulerIndex D cert hmst)
    (xs ys : List (Fin I.M × OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I) :
    ownerRunActivationEvents D cert hmst I (xs ++ ys) st =
      ownerRunActivationEvents D cert hmst I ys (ownerRunActivationEvents D cert hmst I xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih => exact ih _

theorem ownerRunActivationList_events (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (cells : List (OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I) :
    ownerRunActivationEvents D cert hmst I (cells.map fun cell => (m,cell)) st =
      (ownerRunActivationList D cert hmst I cells st).val := by
  induction cells generalizing st with
  | nil => rfl
  | cons cell rest ih => exact ih _

theorem ownerRunMarkers_events (I : OwnerSchedulerIndex D cert hmst)
    (markers : List (Fin I.M)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerRunMarkers D cert hmst I markers st).val =
      ownerRunActivationEvents D cert hmst I
        (markers.flatMap fun m => (I.activations m).map fun cell => (m,cell)) st := by
  induction markers generalizing st with
  | nil => rfl
  | cons m rest ih =>
    simp only [ownerRunMarkers,Comp.bind_val',Comp.emit_val,List.flatMap_cons,ownerRunActivationEvents_append,
      ownerRunActivationList_events,ih]

theorem ownerTemporal_retarget (I : OwnerSchedulerIndex D cert hmst)
    (previous current : Fin I.M) (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerTemporalInvariant D cert hmst I previous eligible clock st)
    (hrank : I.markerOrder.idxOf previous ≤ I.markerOrder.idxOf current)
    (hb : OwnerExactBeforeMarker D cert hmst I st current) :
    OwnerTemporalInvariant D cert hmst I current eligible clock st := by
  exact ⟨h.numeric,ownerClockProvenance_mono D cert hmst I previous current clock h.provenance hrank,
    ⟨h.graph.base,h.graph.external,hb,h.graph.lifecycle⟩,h.frontiers,h.ready,h.cap,h.covered⟩

theorem ownerInitialize_temporal_of_before (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (hb : OwnerExactBeforeMarker D cert hmst I (ownerInitialize D cert hmst I).val m) :
    OwnerTemporalInvariant D cert hmst I m (fun _ => True) (fun _ => 0)
      (ownerInitialize D cert hmst I).val := by
  refine ⟨ownerInitialize_registrationInv D cert hmst I,
    ownerClockProvenance_zero D cert hmst I m,?_,?_,?_,?_,fun _ => Or.inl trivial⟩
  · exact ⟨ownerInitialize_baseOffersPosted D cert hmst I,ownerInitialize_externalRelaxed D cert hmst I,hb,
      fun a s hs => ownerInitialize_protectedLifecycle D cert hmst I a s hs⟩
  · intro a s hs
    exact ownerProtectedBefore_zero D cert hmst I a s
  · intro a ha s hs
    exact ownerInitialize_cellReady D cert hmst I a s hs
  · intro a hregistered x
    rw [ownerInitialize_registered] at hregistered
    cases hregistered
end SSSP.Auxiliary
