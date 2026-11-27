import SSSP.Local.RetainedOwnerSteinerDegreeStepSemantics

/-! Convert A₀ bits into pivot bits using the completed retained degree cells.
An existing true bit is kept; every other bit is overwritten by the actual
word comparison 3≤degree. No Boolean-or formula is evaluated for free. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace DegreeState
variable {input : RetainedMSTSelectionInput G T root capacity live}

@[inline] def setPivotFlag (state : DegreeState input) (v : Fin G.n) (flag : Bool) : Comp (DegreeState input) :=by
  let stored:=state.values.setMarked v flag
  exact {
    val:={
      values:=stored.val
      degree:=state.degree
      degree_owned:=state.degree_owned
      all_disjoint:=by simpa only [stored,State.setMarked_pending,State.setMarked_span] using state.all_disjoint }
    trace:=stored.trace }

@[simp] theorem setPivotFlag_cost (state : DegreeState input) (v : Fin G.n) (flag : Bool) :
    (state.setPivotFlag v flag).cost=4:=State.setMarked_cost state.values v flag
@[simp] theorem setPivotFlag_degree (state : DegreeState input) (v : Fin G.n) (flag : Bool) :
    (state.setPivotFlag v flag).val.degree=state.degree:=rfl
@[simp] theorem setPivotFlag_pending (state : DegreeState input) (v : Fin G.n) (flag : Bool) :
    (state.setPivotFlag v flag).val.values.pending=state.values.pending:=rfl
end DegreeState

@[inline] def pivotFlagStep (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v : Fin G.n) : Comp (DegreeState input) :=
  Comp.bind (readRetainedScalar state.values.marked state.values.marked_owned v) fun old =>
  Comp.bind (Comp.branchValue old) fun keep =>
    if keep then Comp.pure state else
      Comp.bind (readRetainedScalar state.degree state.degree_owned v) fun degree =>
      Comp.bind (Comp.emit .wordCmp (decide (3≤degree))) fun branchPoint =>
        state.setPivotFlag v branchPoint

 theorem pivotFlagStep_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v : Fin G.n) : (pivotFlagStep input state v).cost≤14 :=by
  unfold pivotFlagStep
  simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.branchValue_cost]
  split
  · simp only [Comp.pure_cost];omega
  · simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.emit_cost,DegreeState.setPivotFlag_cost];omega

 theorem pivotFlagStep_degree (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v : Fin G.n) : (pivotFlagStep input state v).val.degree=state.degree :=by
  unfold pivotFlagStep
  simp only [Comp.bind_val']
  split
  · rfl
  · simp only [Comp.bind_val',DegreeState.setPivotFlag_degree]

end SSSP.Local.RetainedOwnerResidual
