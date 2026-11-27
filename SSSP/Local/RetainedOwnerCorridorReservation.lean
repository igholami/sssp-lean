import SSSP.Local.RetainedOwnerCorridorColumns
import SSSP.Local.RetainedOwnerPrefixFrame
import SSSP.Primitives.RetainedPrefixAllocationFrame

/-! Four unread scalar reservations for at most two corridor rows per vertex.
Each allocation advances the actual caller arena. Unused suffix cells are
never read and no old live column is released. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false


namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
  {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure CorridorReservation (input : RetainedMSTSelectionInput G T root capacity live) where
  reservedWord : ℕ
  reserved_eq : reservedWord=2*G.n
  first : RetainedPrefixAllocation (Fin G.n) reservedWord input.graph.arena live
  second : RetainedPrefixAllocation (Fin G.n) reservedWord first.after (first.table.span::live)
  third : RetainedPrefixAllocation ℝ reservedWord second.after (second.table.span::first.table.span::live)
  fourth : RetainedPrefixAllocation (Fin G.n) reservedWord third.after
    (third.table.span::second.table.span::first.table.span::live)
  first_empty : first.table.written=0
  second_empty : second.table.written=0
  third_empty : third.table.written=0
  fourth_empty : fourth.table.written=0

noncomputable def reserveOwnerCorridors (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+12+8*input.graph.nWord≤capacity) : Comp (CorridorReservation input) :=
  input.graph.readNodeCount.bindCertified fun count count_eq=>
  (Comp.emit .wordShift (count*2)).bindCertified fun reserved reserved_eq=>
  (Comp.emit .realZero (0 : ℝ)).bindCertified fun zero zero_eq=>
    have same : reserved=2*G.n :=by
      rw [reserved_eq,Comp.emit_val,count_eq,ReadonlyGraphInput.readNodeCount_val]
      omega
    have room : input.graph.arena.cursor+12+4*reserved≤capacity :=by
      rw [same,←input.graph.nWord_eq]
      omega
    (Comp.invoke fun _=>reserveRetainedScalarPrefix (.index G.n) input.rootWord input.graph.arena live
      input.graph.bounded input.graph.disjoint reserved (by omega)).bindCertified fun first first_eq=>
    have room2 : first.after.cursor+3+reserved≤capacity :=by rw [first.after_cursor];omega
    (Comp.invoke fun _=>reserveRetainedScalarPrefix (.index G.n) input.rootWord first.after (first.table.span::live)
      first.live_bounded first.owned.2 reserved room2).bindCertified fun second second_eq=>
    have room3 : second.after.cursor+3+reserved≤capacity :=by rw [second.after_cursor,first.after_cursor];omega
    (Comp.invoke fun _=>reserveRetainedScalarPrefix .real zero second.after (second.table.span::first.table.span::live)
      second.live_bounded second.owned.2 reserved room3).bindCertified fun third third_eq=>
    have room4 : third.after.cursor+3+reserved≤capacity :=by rw [third.after_cursor,second.after_cursor,first.after_cursor];omega
    (Comp.invoke fun _=>reserveRetainedScalarPrefix (.index G.n) input.rootWord third.after
      (third.table.span::second.table.span::first.table.span::live)
      third.live_bounded third.owned.2 reserved room4).bindCertified fun fourth fourth_eq=>
    Comp.pure {
      reservedWord:=reserved
      reserved_eq:=same
      first:=first
      second:=second
      third:=third
      fourth:=fourth
      first_empty:=by rw [first_eq,Comp.invoke_val];rfl
      second_empty:=by rw [second_eq,Comp.invoke_val];rfl
      third_empty:=by rw [third_eq,Comp.invoke_val];rfl
      fourth_empty:=by rw [fourth_eq,Comp.invoke_val];rfl }

 theorem reserveOwnerCorridors_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+12+8*input.graph.nWord≤capacity) :
    (reserveOwnerCorridors input space).cost=51 :=by
  simp only [reserveOwnerCorridors,Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,
    Comp.emit_cost,Comp.invoke_cost,reserveRetainedScalarPrefix_cost,Comp.pure_cost]

end SSSP.Local.RetainedOwnerResidual
