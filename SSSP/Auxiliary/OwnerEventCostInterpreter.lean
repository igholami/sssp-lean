import SSSP.Auxiliary.OwnerEventInterpreter
import SSSP.Auxiliary.OwnerSchedulerHistory
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerActivationEventsCost (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.M × OwnerFamilyActivation I.F) → OwnerSchedulerState D cert hmst I → ℕ
  | [], _ => 0
  | (_,cell) :: rest, st => (ownerRunActivation D cert hmst I cell st).cost +
      ownerActivationEventsCost I rest (ownerRunActivation D cert hmst I cell st).val

noncomputable def ownerActivationEventsHistory (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.M × OwnerFamilyActivation I.F) → OwnerSchedulerState D cert hmst I →
      List (OwnerSchedulerEvent D cert hmst I)
  | [], _ => []
  | (_,cell) :: rest, st => ownerActivation_history D cert hmst I cell st ++
      ownerActivationEventsHistory I rest (ownerRunActivation D cert hmst I cell st).val

theorem ownerActivationEventsCost_append (I : OwnerSchedulerIndex D cert hmst)
    (xs ys : List (Fin I.M × OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I) :
    ownerActivationEventsCost D cert hmst I (xs++ys) st = ownerActivationEventsCost D cert hmst I xs st +
      ownerActivationEventsCost D cert hmst I ys (ownerRunActivationEvents D cert hmst I xs st) := by
  induction xs generalizing st with
  | nil => simp only [List.nil_append,ownerActivationEventsCost,ownerRunActivationEvents,Nat.zero_add]
  | cons x rest ih => simp only [List.cons_append,ownerActivationEventsCost,ownerRunActivationEvents,ih,Nat.add_assoc]

theorem ownerActivationEventsHistory_append (I : OwnerSchedulerIndex D cert hmst)
    (xs ys : List (Fin I.M × OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I) :
    ownerActivationEventsHistory D cert hmst I (xs++ys) st = ownerActivationEventsHistory D cert hmst I xs st ++
      ownerActivationEventsHistory D cert hmst I ys (ownerRunActivationEvents D cert hmst I xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append,ownerActivationEventsHistory,ownerRunActivationEvents,ih,List.append_assoc]

theorem ownerRunActivationList_events_cost (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (cells : List (OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerRunActivationList D cert hmst I cells st).cost =
      ownerActivationEventsCost D cert hmst I (cells.map fun cell => (m,cell)) st := by
  induction cells generalizing st with
  | nil => rfl
  | cons cell rest ih => simp only [ownerRunActivationList,Comp.bind_cost',List.map_cons,ownerActivationEventsCost,ih]

theorem ownerActivationList_events_history (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (cells : List (OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I) :
    ownerActivationList_history D cert hmst I cells st =
      ownerActivationEventsHistory D cert hmst I (cells.map fun cell => (m,cell)) st := by
  induction cells generalizing st with
  | nil => rfl
  | cons cell rest ih => simp only [ownerActivationList_history,List.map_cons,ownerActivationEventsHistory,ih]

theorem ownerRunMarkers_events_cost (I : OwnerSchedulerIndex D cert hmst)
    (markers : List (Fin I.M)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerRunMarkers D cert hmst I markers st).cost = markers.length +
      ownerActivationEventsCost D cert hmst I
        (markers.flatMap fun m => (I.activations m).map fun cell => (m,cell)) st := by
  induction markers generalizing st with
  | nil => rfl
  | cons m rest ih =>
    simp only [ownerRunMarkers,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,List.flatMap_cons,
      ownerActivationEventsCost_append,ownerRunActivationList_events,ih,List.length_cons]
    rw [ownerRunActivationList_events_cost D cert hmst I m (I.activations m) st]
    omega

theorem ownerMarkers_events_history (I : OwnerSchedulerIndex D cert hmst)
    (markers : List (Fin I.M)) (st : OwnerSchedulerState D cert hmst I) :
    ownerMarkers_history D cert hmst I markers st = ownerActivationEventsHistory D cert hmst I
      (markers.flatMap fun m => (I.activations m).map fun cell => (m,cell)) st := by
  induction markers generalizing st with
  | nil => rfl
  | cons m rest ih =>
    simp only [ownerMarkers_history,List.flatMap_cons,ownerActivationEventsHistory_append,
      ownerRunActivationList_events,ih]
    rw [ownerActivationList_events_history D cert hmst I m (I.activations m) st]
end SSSP.Auxiliary
