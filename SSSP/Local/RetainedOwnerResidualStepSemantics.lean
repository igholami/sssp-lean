import SSSP.Local.RetainedOwnerResidualSpans

/-! Proof-only views of the physical residual update. These functions are
never callbacks used to obtain runtime cell contents. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace State
variable {input : RetainedMSTSelectionInput G T root capacity live}

abbrev pendingValue (state : State input) (v : Fin G.n) : ℕ :=
  state.pending.cells[v.val]'(by rw [state.pending.size_eq];exact v.isLt)
abbrev markedValue (state : State input) (v : Fin G.n) : Bool :=
  state.marked.cells[v.val]'(by rw [state.marked.size_eq];exact v.isLt)

 theorem setMarked_value (state : State input) (v u : Fin G.n) (value : Bool) :
    (state.setMarked v value).val.markedValue u=if v=u then value else state.markedValue u :=
  writeRetainedScalar_at state.marked state.marked_owned v u value
 theorem setPending_value (state : State input) (v u : Fin G.n) (value : ℕ) :
    (state.setPending v value).val.pendingValue u=if v=u then value else state.pendingValue u :=
  writeRetainedScalar_at state.pending state.pending_owned v u value
end State

 theorem step_marked_value (input : RetainedMSTSelectionInput G T root capacity live) (blockWord : ℕ)
    (state : State input) (v u : Fin G.n) :
    (step input blockWord state v).val.markedValue u=
      if v=u then decide (blockWord ≤ state.pendingValue v) else state.markedValue u :=by
  unfold step
  simp only [Comp.bind_val',readRetainedScalar_val,Comp.emit_val,Comp.bindCertified_val]
  split <;> simp only [Comp.pure_val,State.markedValue,addParent_marked]
  all_goals exact State.setMarked_value state v u _

end SSSP.Local.RetainedOwnerResidual
