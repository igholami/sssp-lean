import SSSP.Local.RetainedOwnerCorridorBuffer
import SSSP.Local.RetainedOwnerCutReframe
import SSSP.Local.RetainedOwnerCorridorEmitStep

/-! Administrative initial state using the four returned reservations and
preserving every live owner input/cut column in the advanced arena. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
  {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def initialBufferedOwnerState (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) (reservation : CorridorReservation input) :
    BufferedOwnerCutState reservation.frame reservation.reservedWord := {
  cuts:=state.reframe reservation.fourth.after reservation.fourth.live_bounded reservation.fourth.owned.2
    (by intro span member;simp only [List.mem_cons];exact Or.inr (Or.inr (Or.inr (Or.inr member))))
  columns:=reservation.buffers }

 theorem initialBufferedOwnerState_empty (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) (reservation : CorridorReservation input) :
    (initialBufferedOwnerState input state reservation).columns.source.written=0:=reservation.first_empty

 theorem initialBufferedOwnerState_room (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) (reservation : CorridorReservation input) :
    (initialBufferedOwnerState input state reservation).columns.source.written+
      2*reservation.frame.graph.nWord≤reservation.reservedWord :=by
  rw [initialBufferedOwnerState_empty]
  have reserved_eq:=reservation.reserved_eq
  have nodes_eq:=reservation.frame.graph.nWord_eq
  omega

end SSSP.Local.RetainedOwnerResidual
