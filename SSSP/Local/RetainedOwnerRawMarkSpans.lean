import SSSP.Local.RetainedOwnerRawMarks
import SSSP.Local.RetainedOwnerResidualSpans

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem finishRawMarks_spans (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (initial : State input) :
    (finishRawMarks input blockWord initial).val.pending.span=initial.pending.span ∧
    (finishRawMarks input blockWord initial).val.marked.span=initial.marked.span :=by
  have h:=run_spans input blockWord G.n (by rw [input.graph.nWord_eq]) initial
  unfold finishRawMarks
  simp only [Comp.bindCertified_val,ReadonlyGraphInput.readNodeCount_val,Comp.bind_val',
    Comp.invoke_val,Comp.emit_val,Nat.zero_add]
  split
  · simpa only [Comp.bind_val',Comp.emit_val,Comp.invoke_val,State.setMarked_pending,State.setMarked_span] using h
  · simpa only [Comp.pure_val] using h

end SSSP.Local.RetainedOwnerResidual
