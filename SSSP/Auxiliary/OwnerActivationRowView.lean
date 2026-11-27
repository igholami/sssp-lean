import SSSP.Auxiliary.OwnerWidthRows
import SSSP.Auxiliary.OwnerActivationConstruction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  {hmst : T.IsMST} (markers : OwnerMarkerArrays (D := D) (cert := cert))
  (I : OwnerSchedulerIndex D cert hmst)
  (address : Fin markers.size ≃ Fin I.M)
  (rows : Fin I.F → RetainedOwnerWidthCalendar markers)

/-- A logical list view of the starting IDs in the shared row, excluding its
terminal marker. Activation scanning reads these addresses directly; this
view does not allocate a second per-family calendar. -/
noncomputable def ownerActivationRowCells (f : Fin I.F) : List (Fin I.M) :=
  List.ofFn fun i : Fin (rows f).count =>
    address ((rows f).ids[i.val]'(by have h:=(rows f).ids_size;omega))

noncomputable def ownerActivationCalendarFromRows
    (equiv : Fin markers.size ≃ Fin (markerDAG D cert).k)
    (hlabels : ∀id,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv id)=markers.labels id)
    (haddress : ∀id,I.markerOf (address id)=equiv id)
    (hpiece : ∀f,(rows f).piece=graphPieceRep D cert (ownerFamilyAnchor D cert hmst I f))
    (hq : ∀f,(rows f).q=qIdx D cert (ownerFamilyAnchor D cert hmst I f))
    (hwidth : ∀f,(rows f).width=I.width f)
    (horizon : Fin I.F → ℝ)
    (hhorizon : ∀f,horizon f=familyHorizon D cert (I.familyID f).1 (I.familyID f).2) :
    OwnerActivationCalendarInput D cert hmst I := {
  start := fun id=>(markers.labels (address.symm id)).2
  width := fun f=>(rows f).width
  horizon := horizon
  cells := ownerActivationRowCells markers I address rows
  width_eq := hwidth
  horizon_eq := hhorizon
  length_eq := fun f=>by
    simp only [ownerActivationRowCells,List.length_ofFn]
    rw [(rows f).count_eq,hpiece,hq]
    rfl
  marker_at := by
    intro f i
    have hi : i.val<(rows f).count := by simpa only [ownerActivationRowCells,List.length_ofFn] using i.isLt
    have hb : i.val<(rows f).ids.size := by have h:=(rows f).ids_size;omega
    have hr:=(rows f).marker_at markers equiv hlabels ⟨i.val,hb⟩
    unfold OwnerFamilyMarker
    simp only [ownerActivationRowCells,List.getElem_ofFn,haddress]
    simpa only [hpiece,hq] using hr
  start_at := by
    intro f i
    have hi : i.val<(rows f).count := by simpa only [ownerActivationRowCells,List.length_ofFn] using i.isLt
    have hb : i.val<(rows f).ids.size := by have h:=(rows f).ids_size;omega
    have hr:=congrArg Prod.snd ((rows f).labels_correct ⟨i.val,hb⟩)
    simp only [ownerActivationRowCells,List.getElem_ofFn,Equiv.symm_apply_apply]
    simpa only [hwidth] using hr }
end SSSP.Auxiliary
