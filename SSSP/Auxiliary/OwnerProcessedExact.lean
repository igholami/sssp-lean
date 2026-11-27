import SSSP.Auxiliary.OwnerActivationSequence
import SSSP.Auxiliary.OwnerFamilyPhysical
import SSSP.Auxiliary.OwnerCalendarCoverage
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerProcessedExact (I : OwnerSchedulerIndex D cert hmst)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ m cell, (m,cell) ∈ events → ∀ v (hv : v ≠ auxRoot D cert),
    I.familyOf (I.atomOfVertex v hv) = cell.family →
    cell.left ≤ J_aux D cert v → J_aux D cert v < cell.right →
    OwnerPhysicalEmitted D cert hmst I st v

theorem ownerProcessedExact_advance (I : OwnerSchedulerIndex D cert hmst)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    {st st' : OwnerSchedulerState D cert hmst I} (ha : OwnerStateAdvance D cert hmst I st st')
    (hp : OwnerProcessedExact D cert hmst I events st) : OwnerProcessedExact D cert hmst I events st' := by
  intro m cell hm v hv hf hl hr
  exact ownerPhysicalEmitted_advance D cert hmst I ha v (hp m cell hm v hv hf hl hr)

theorem ownerProcessedExact_add (I : OwnerSchedulerIndex D cert hmst)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (st : OwnerSchedulerState D cert hmst I) (hr : OwnerStorageReady D cert hmst I st)
    (hp : OwnerProcessedExact D cert hmst I events st)
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (hbefore : ∀ a, I.familyOf a = cell.family → ∀ s, st.localState a = some s →
      ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s (I.localRoot a) cell.right) :
    OwnerProcessedExact D cert hmst I (events ++ [(m,cell)]) st := by
  intro n other hm v hv hf hl hd
  rcases List.mem_append.mp hm with hm | hm
  · exact hp n other hm v hv hf hl hd
  · have heq := List.mem_singleton.mp hm
    cases heq
    exact ownerFamily_before_physical D cert hmst I st hr cell.family cell.right hbefore v hv hf hd

theorem ownerProcessedExact_before_event (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (events : List (Fin I.M × OwnerFamilyActivation I.F)) (hs : OwnerActivationSequence D cert hmst I events)
    (pre rest : List (Fin I.M × OwnerFamilyActivation I.F)) (m : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (heq : events = pre ++ (m,cell) :: rest)
    (st : OwnerSchedulerState D cert hmst I) (hp : OwnerProcessedExact D cert hmst I pre st) :
    OwnerExactBeforeMarker D cert hmst I st m := by
  intro v hv htime
  obtain ⟨previous,source,hsource,hfamily,hl,hr,hmarker⟩ := ownerPhysical_activation_marker D cert hmst I hc v hv
  have hrank : I.markerOrder.idxOf previous < I.markerOrder.idxOf m := by
    calc
      _ = (ownerMarkerOrder D cert hmst I).idxOf (I.markerOf previous) := (ownerMarkerOrder_idx D cert hmst I previous).symm
      _ = (ownerMarkerOrder D cert hmst I).idxOf (cellStartMarker D cert hv (J_aux_sandwich D cert hmst v).2.1) := congrArg (fun z => (ownerMarkerOrder D cert hmst I).idxOf z) hmarker
      _ < _ := htime
  have hmem := ownerActivationSequence_earlier D cert hmst I events hs pre rest m cell heq previous source hsource hrank
  exact hp previous source hmem v hv hfamily.symm hl hr

theorem ownerProcessedExact_all (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (events : List (Fin I.M × OwnerFamilyActivation I.F)) (hs : OwnerActivationSequence D cert hmst I events)
    (st : OwnerSchedulerState D cert hmst I) (hp : OwnerProcessedExact D cert hmst I events st) :
    ∀ v, v ≠ auxRoot D cert → OwnerPhysicalEmitted D cert hmst I st v := by
  intro v hv
  obtain ⟨m,cell,hm,hf,hl,hr⟩ := ownerPhysical_activation D cert hmst I hc v hv
  exact hp m cell (hs.complete m cell hm) v hv hf.symm hl hr
end SSSP.Auxiliary
