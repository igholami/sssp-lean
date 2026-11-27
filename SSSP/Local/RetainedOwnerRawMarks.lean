import SSSP.Local.RetainedOwnerResidualRun
import SSSP.Local.RetainedOwnerMarkCount

/-! The raw separator stage, including the paper's empty-set fallback. The
fallback decision reads and counts the actual retained mark cells. The root
register is copied only when that counted set is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def finishRawMarks (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (initial : State input) : Comp (State input) :=
  input.graph.readNodeCount.bindCertified fun count same =>
    have bound : count ≤ input.graph.nWord :=by
      rw [ReadonlyGraphInput.readNodeCount_val] at same
      rw [same,input.graph.nWord_eq]
    Comp.bind (Comp.invoke fun _=>run input blockWord count bound initial) fun swept =>
    Comp.bind (Comp.emit .wordAdd (0+0)) fun zero =>
    Comp.bind (Comp.invoke fun _=>countMarked input swept count zero bound) fun markedCount =>
    Comp.bind (Comp.wordZeroGuard markedCount) fun empty =>
      if empty.val then
        Comp.bind (Comp.emit .wordAdd input.rootWord) fun rootIndex =>
          Comp.invoke fun _=>swept.setMarked rootIndex empty.val
      else Comp.pure swept

 theorem finishRawMarks_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (initial : State input) :
    (finishRawMarks input blockWord initial).cost ≤ 46*input.graph.nWord+17 :=by
  unfold finishRawMarks
  simp only [Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,
    ReadonlyGraphInput.readNodeCount_val,Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,
    Comp.emit_cost,Comp.emit_val,Comp.wordZeroGuard_cost,Nat.zero_add]
  have hr:=run_cost input blockWord G.n (by rw [input.graph.nWord_eq]) initial
  have hc:=countMarked_cost input (run input blockWord G.n (by rw [input.graph.nWord_eq]) initial).val
    G.n 0 (by rw [input.graph.nWord_eq])
  split <;> simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.invoke_cost,
    State.setMarked_cost,Comp.pure_cost]
  all_goals
    conv_rhs => rw [input.graph.nWord_eq]
    omega

end SSSP.Local.RetainedOwnerResidual
