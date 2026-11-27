import SSSP.Local.RetainedOwnerInitialState
import SSSP.Local.RetainedOwnerFallbackCorrectness

/-! Complete physical initial-separator construction. The initialized columns
are consumed once, and only the current mutated columns and the extended input
frame are returned. The initial array values survive solely in erased proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure Output (input : RetainedMSTSelectionInput G T root capacity live) (columns : InitialColumns input) where
  frame : RetainedMSTSelectionInput G T root capacity (columns.marked.table.span::columns.pending.table.span::live)
  state : State frame
  frame_eq : frame=columns.extendedInput

noncomputable def buildOwnerSeparator (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (space : input.graph.arena.cursor+6+2*input.graph.nWord ≤ capacity) :
    Comp (Output input (buildInitialColumns input space).val) :=by
  let initialized:=Comp.invoke fun _=>buildInitialColumns input space
  let frame:=initialized.val.extendedInput
  let marked:=Comp.invoke fun _=>finishRawMarks frame blockWord initialized.val.state
  exact {
    val:={frame:=frame,state:=marked.val,frame_eq:=rfl}
    trace:=initialized.trace++marked.trace }

 theorem buildOwnerSeparator_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (space : input.graph.arena.cursor+6+2*input.graph.nWord ≤ capacity) :
    (buildOwnerSeparator input blockWord space).cost ≤ 62*input.graph.nWord+54 :=by
  unfold buildOwnerSeparator
  simp only [Comp.cost,List.length_append]
  change (Comp.invoke fun _=>buildInitialColumns input space).cost+
    (Comp.invoke fun _=>finishRawMarks (buildInitialColumns input space).val.extendedInput blockWord
      (buildInitialColumns input space).val.state).cost ≤ _
  rw [Comp.invoke_cost,Comp.invoke_cost,buildInitialColumns_cost]
  have bound:=finishRawMarks_cost (buildInitialColumns input space).val.extendedInput blockWord
    (buildInitialColumns input space).val.state
  change (finishRawMarks (buildInitialColumns input space).val.extendedInput blockWord
    (buildInitialColumns input space).val.state).cost ≤ 46*input.graph.nWord+17 at bound
  omega

 theorem buildOwnerSeparator_correct {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (input : RetainedMSTSelectionInput G.toMultigraph T G.defaultRoot capacity live)
    (blockWord : ℕ) (space : input.graph.arena.cursor+6+2*input.graph.nWord ≤ capacity) (v : Fin G.n) :
    (buildOwnerSeparator input blockWord space).val.state.markedValue v=true ↔v∈markSetA0 G T blockWord :=by
  change (finishRawMarks (buildInitialColumns input space).val.extendedInput blockWord
    (buildInitialColumns input space).val.state).val.markedValue v=true ↔_
  exact finishRawMarks_correct _ blockWord _ (InitialColumns.state_pending _) (InitialColumns.state_marked _) v

end SSSP.Local.RetainedOwnerResidual
