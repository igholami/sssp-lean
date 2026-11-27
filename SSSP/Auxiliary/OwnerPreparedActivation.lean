import SSSP.Auxiliary.OwnerIndexTables
import SSSP.Auxiliary.OwnerActivationRowView
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)
  (tables : OwnerIndexTables data hmst)
  (markers : OwnerSchedulerMarkerData (D := D) (cert := cert))
  (rows : Fin tables.families.topology.groups.size → RetainedOwnerWidthCalendar markers.arrays)
  (hpiece : ∀f,(rows f).piece=(tables.families.requests.get data tables.families.topology f).piece)
  (hq : ∀f,(rows f).q=(tables.families.requests.get data tables.families.topology f).q.val)

/-- Instantiate the scheduler activation calendar with the retained rows found
by the family-key join. The view reads the shared marker store and retained
family horizon fields. -/
noncomputable def OwnerIndexTables.activationCalendar :
    OwnerActivationCalendarInput D cert hmst (tables.index data hmst markers) := by
  let I:=tables.index data hmst markers
  have hp : ∀f,(rows f).piece=graphPieceRep D cert (ownerFamilyAnchor D cert hmst I f) := by
    intro f
    exact (hpiece f).trans (tables.families.requests.get data tables.families.topology f).piece_eq
  have hq' : ∀f,(rows f).q=qIdx D cert (ownerFamilyAnchor D cert hmst I f) := by
    intro f
    rw [hq,(tables.families.requests.get data tables.families.topology f).q_eq]
    change (tables.families.topology.familyID f).2=qIdx D cert
      (familyAnchor data tables.families.topology f)
    rw [familyAnchor_firstKey]
    exact (tables.families.topology.firstKey f).q_eq
  have hw : ∀f,(rows f).width=I.width f := by
    intro f
    rw [(rows f).width_eq,hp,hq']
    change qVal D cert (familyAnchor data tables.families.topology f)=
      (tables.families.headers.get data tables.families.topology f).width
    rw [(tables.families.headers.get data tables.families.topology f).width_eq,
      (tables.families.headers.get data tables.families.topology f).id_eq]
    apply family_atom_qVal_eq
    apply (mem_familyOrderedAtoms_iff D cert _ _ _).mp
    rw [←tables.families.topology.familyOrder_reps]
    exact List.mem_map.mpr ⟨⟨0,tables.families.topology.familySize_pos f⟩,List.mem_finRange _,rfl⟩
  exact ownerActivationCalendarFromRows markers.arrays I (Equiv.refl _) rows
    markers.markerEquiv markers.labels_eq (fun _=>rfl) hp hq' hw
    (fun f=>(tables.families.requests.get data tables.families.topology f).horizon)
    (fun f=>(tables.families.requests.get data tables.families.topology f).horizon_eq)
end SSSP.Auxiliary
