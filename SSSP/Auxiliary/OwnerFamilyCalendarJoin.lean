import SSSP.Auxiliary.OwnerPreparedActivation
import SSSP.Auxiliary.OwnerFamilyRowJoin
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)
  (tables : OwnerIndexTables data hmst)
  (markers : OwnerSchedulerMarkerData (D := D) (cert := cert))
  (rows : Array (RetainedOwnerWidthCalendar markers.arrays))

def retainedOwnerWidthQ (row : RetainedOwnerWidthCalendar markers.arrays) :
    Fin (21*(auxGraph D cert).n+1) := by
  refine ⟨row.q,?_⟩
  obtain ⟨v,hv,hq⟩:=Finset.mem_image.mp row.occupied
  have hc : row.piece≠auxRoot D cert :=
    (mem_nonRootVerts_iff D cert _).mp (graphPieceReps_subset_nonRoot D cert row.piece_mem)
  have hvn:=mem_graphPieceOf_ne_root D cert hc hv
  rw [←hq]
  exact (ownerGridIndex_bounds v hvn).1

noncomputable def ownerFamilyCalendarLookup
    (complete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q) :=
  joinOwnerFamilyWidthRows data tables.families.topology tables.families.requests
    (fun i : Fin rows.size=>rows[i.val].piece)
    (fun i : Fin rows.size=>retainedOwnerWidthQ markers rows[i.val]) complete

/-- The lookup points into the shared row table; no calendar is duplicated for
families with equal width keys. -/
noncomputable def ownerFamilyJoinedRows
    (complete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q)
    (f : Fin tables.families.topology.groups.size) : RetainedOwnerWidthCalendar markers.arrays :=
  rows[((ownerFamilyCalendarLookup data hmst tables markers rows complete).val.get _ _ _ _ f).val]

noncomputable def ownerJoinedActivationCalendar
    (complete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q) :
    OwnerActivationCalendarInput D cert hmst (tables.index data hmst markers) := by
  let lookup:=(ownerFamilyCalendarLookup data hmst tables markers rows complete).val
  apply tables.activationCalendar data hmst markers
    (ownerFamilyJoinedRows data hmst tables markers rows complete)
  · intro f
    exact (lookup.get_matches _ _ _ _ f).1.symm
  · intro f
    exact (congrArg Fin.val (lookup.get_matches _ _ _ _ f).2).symm
/-- Execute the pointer join and retain its returned cache in the calendar view.
The resulting input shares row storage; activation scanning performs the
per-cell reads. -/
noncomputable def buildOwnerJoinedActivationCalendar
    (complete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q) :
    Comp (OwnerActivationCalendarInput D cert hmst (tables.index data hmst markers)) :=
  {val:=ownerJoinedActivationCalendar data hmst tables markers rows complete,
   trace:=(ownerFamilyCalendarLookup data hmst tables markers rows complete).trace}

theorem buildOwnerJoinedActivationCalendar_cost
    (complete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q) :
    (buildOwnerJoinedActivationCalendar data hmst tables markers rows complete).cost≤
      40*(tables.families.topology.groups.size+rows.size)+
      7*((auxGraph D cert).n+(21*(auxGraph D cert).n+1))+
      8*Nat.clog 2 (21*(auxGraph D cert).n+1)+5 :=
  joinOwnerFamilyWidthRows_cost data tables.families.topology tables.families.requests
    (fun i : Fin rows.size=>rows[i.val].piece)
    (fun i : Fin rows.size=>retainedOwnerWidthQ markers rows[i.val]) complete
end SSSP.Auxiliary
