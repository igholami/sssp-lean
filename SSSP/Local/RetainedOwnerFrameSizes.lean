import SSSP.Local.RetainedOwnerSeparatorConstruction
import SSSP.Local.RetainedOwnerSteinerDegrees

/-! Exact cursor/size receipts for composing the actual owner stages in one
bounded ambient arena. These are storage-shape facts, not cost premises. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem buildOwnerSeparator_nWord (input : RetainedMSTSelectionInput G T root capacity live)
    (b : ℕ) (space : input.graph.arena.cursor+6+2*input.graph.nWord ≤ capacity) :
    (buildOwnerSeparator input b space).val.frame.graph.nWord=input.graph.nWord :=rfl

 theorem buildOwnerSeparator_cursor (input : RetainedMSTSelectionInput G T root capacity live)
    (b : ℕ) (space : input.graph.arena.cursor+6+2*input.graph.nWord ≤ capacity) :
    (buildOwnerSeparator input b space).val.frame.graph.arena.cursor=
      input.graph.arena.cursor+6+2*input.graph.nWord :=by
  let columns:=(buildInitialColumns input space).val
  have first:=columns.pending.after_cursor
  have second:=columns.marked.after_cursor
  have size:=columns.nodeWord_eq
  have original:=input.graph.nWord_eq
  change columns.marked.after.cursor=_
  omega

 theorem buildSteinerDegrees_nWord (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildSteinerDegrees input initial space).val.frame.graph.nWord=input.graph.nWord :=rfl

 theorem buildSteinerDegrees_cursor (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildSteinerDegrees input initial space).val.frame.graph.arena.cursor=
      input.graph.arena.cursor+3+input.graph.nWord :=by
  let column:=(buildDegreeColumn input space).val
  have next:=column.allocation.after_cursor
  have size:=column.nodeWord_eq
  have original:=input.graph.nWord_eq
  change column.allocation.after.cursor=_
  omega

end SSSP.Local.RetainedOwnerResidual
