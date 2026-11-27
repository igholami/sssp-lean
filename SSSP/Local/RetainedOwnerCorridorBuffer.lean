import SSSP.Local.RetainedOwnerCorridorReservation
import SSSP.Local.RetainedOwnerCutInitialization
import SSSP.Local.RetainedOwnerReframe

/-! Alias the four genuinely allocated prefix descriptors in their final
ambient frame. Old columns remain live and no data is reconstructed. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
  {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def CorridorReservation.frame {input : RetainedMSTSelectionInput G T root capacity live}
    (columns : CorridorReservation input) :=
  (((input.extendPrefix columns.first).extendPrefix columns.second).extendPrefix columns.third).extendPrefix columns.fourth

@[inline] def CorridorReservation.buffers {input : RetainedMSTSelectionInput G T root capacity live}
    (columns : CorridorReservation input) : CorridorColumns G capacity
      (columns.fourth.table.span::columns.third.table.span::columns.second.table.span::columns.first.table.span::live)
      columns.reservedWord := {
  source:=columns.first.table
  target:=columns.second.table
  length:=columns.third.table
  cutChild:=columns.fourth.table
  source_owned:=⟨by simp,columns.fourth.owned.2⟩
  target_owned:=⟨by simp,columns.fourth.owned.2⟩
  length_owned:=⟨by simp,columns.fourth.owned.2⟩
  cutChild_owned:=columns.fourth.owned
  target_written:=columns.second_empty.trans columns.first_empty.symm
  length_written:=columns.third_empty.trans columns.first_empty.symm
  cutChild_written:=columns.fourth_empty.trans columns.first_empty.symm
  distinct:=by
    have f12 : ScalarSpan.Disjoint columns.first.table.span columns.second.table.span:=
      Or.inl (columns.second.old_before _ (by simp))
    have f13 : ScalarSpan.Disjoint columns.first.table.span columns.third.table.span:=
      Or.inl (columns.third.old_before _ (by simp))
    have f14 : ScalarSpan.Disjoint columns.first.table.span columns.fourth.table.span:=
      Or.inl (columns.fourth.old_before _ (by simp))
    have f23 : ScalarSpan.Disjoint columns.second.table.span columns.third.table.span:=
      Or.inl (columns.third.old_before _ (by simp))
    have f24 : ScalarSpan.Disjoint columns.second.table.span columns.fourth.table.span:=
      Or.inl (columns.fourth.old_before _ (by simp))
    have f34 : ScalarSpan.Disjoint columns.third.table.span columns.fourth.table.span:=
      Or.inl (columns.fourth.old_before _ (by simp))
    simp_all [List.pairwise_cons] }

end SSSP.Local.RetainedOwnerResidual
