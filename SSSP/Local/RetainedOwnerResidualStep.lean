import SSSP.Local.RetainedMSTSelectionInput
import SSSP.Model.ControlPrimitives
import SSSP.Model.CertifiedBind

/-! A physical postorder owner-marking step. Child residuals are accumulated
at their parent, avoiding enumeration of a mathematical children list. The
MST/order inputs are readonly; both mutable columns retain their own spans. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure State (input : RetainedMSTSelectionInput G T root capacity live) where
  pending : RetainedScalarArray capacity ℕ G.n
  marked : RetainedScalarArray capacity Bool G.n
  pending_owned : ScalarArrayOwnership live pending
  marked_owned : ScalarArrayOwnership live marked
  all_disjoint : [marked.span,pending.span,input.graph.source.span,input.graph.target.span,input.graph.weight.span,
    input.selected.span,input.flags.span,input.parentCode.span,input.parentEdge.span,input.depth.span,input.order.span].Pairwise ScalarSpan.Disjoint

namespace State
variable {input : RetainedMSTSelectionInput G T root capacity live}
@[inline] def setMarked (state : State input) (v : Fin G.n) (value : Bool) : Comp (State input) :=by
  let stored:=writeRetainedScalar state.marked state.marked_owned v value
  exact {
    val:={
      pending:=state.pending
      marked:=stored.val
      pending_owned:=state.pending_owned
      marked_owned:=writeRetainedScalar_owned state.marked state.marked_owned v value
      all_disjoint:=by simpa only [stored,writeRetainedScalar_span] using state.all_disjoint }
    trace:=stored.trace }

@[inline] def setPending (state : State input) (v : Fin G.n) (value : ℕ) : Comp (State input) :=by
  let stored:=writeRetainedScalar state.pending state.pending_owned v value
  exact {
    val:={
      pending:=stored.val
      marked:=state.marked
      pending_owned:=writeRetainedScalar_owned state.pending state.pending_owned v value
      marked_owned:=state.marked_owned
      all_disjoint:=by simpa only [stored,writeRetainedScalar_span] using state.all_disjoint }
    trace:=stored.trace }

@[simp] theorem setMarked_cost (state : State input) (v : Fin G.n) (value : Bool) :
    (state.setMarked v value).cost=4 :=writeRetainedScalar_cost state.marked state.marked_owned v value
@[simp] theorem setPending_cost (state : State input) (v : Fin G.n) (value : ℕ) :
    (state.setPending v value).cost=4 :=writeRetainedScalar_cost state.pending state.pending_owned v value
@[simp] theorem setMarked_pending (state : State input) (v : Fin G.n) (value : Bool) :
    (state.setMarked v value).val.pending=state.pending :=rfl
@[simp] theorem setPending_marked (state : State input) (v : Fin G.n) (value : ℕ) :
    (state.setPending v value).val.marked=state.marked :=rfl
@[simp] theorem setMarked_span (state : State input) (v : Fin G.n) (value : Bool) :
    (state.setMarked v value).val.marked.span=state.marked.span :=writeRetainedScalar_span state.marked state.marked_owned v value
@[simp] theorem setPending_span (state : State input) (v : Fin G.n) (value : ℕ) :
    (state.setPending v value).val.pending.span=state.pending.span :=writeRetainedScalar_span state.pending state.pending_owned v value
end State

@[inline] def selectResidual (marked : Bool) (size : ℕ) : Comp ℕ :=
  Comp.bind (Comp.branchValue marked) fun chosen =>
    if chosen then Comp.emit .wordAdd (0+0) else Comp.emit .wordAdd (size+0)
@[simp] theorem selectResidual_val (marked : Bool) (size : ℕ) :
    (selectResidual marked size).val=if marked then 0 else size :=by
  cases marked <;> simp [selectResidual,Comp.bind_val',Comp.branchValue_val,Comp.emit_val]
@[simp] theorem selectResidual_cost (marked : Bool) (size : ℕ) :
    (selectResidual marked size).cost=2 :=by
  cases marked <;> simp [selectResidual,Comp.bind_cost',Comp.branchValue,Comp.emit_cost,Comp.emit_val]

private theorem parentCode_bound (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n)
    (code : ℕ) (same : code=(match (rootedOfTree T root).parent v with | none=>0 | some p=>p.val+1)) :
    code≤G.n :=by
  cases h : (rootedOfTree T root).parent v with
  | none=>simp only [h] at same;omega
  | some p=>
      rw [h] at same
      change code=p.val+1 at same
      have:=p.isLt
      omega

@[inline] def addParent (input : RetainedMSTSelectionInput G T root capacity live) (state : State input)
    (v : Fin G.n) (code residual : ℕ)
    (same : code=(match (rootedOfTree T root).parent v with | none=>0 | some p=>p.val+1))
    (positive : 0<code) : Comp (State input) :=by
  let offset:=Comp.emit .wordSub (code-1)
  have bound : offset.val<G.n :=by have:=parentCode_bound input v code same;change code-1<G.n;omega
  let parent : Fin G.n:=⟨offset.val,bound⟩
  let old:=readRetainedScalar state.pending state.pending_owned parent
  let total:=Comp.emit .wordAdd (old.val+residual)
  let stored:=state.setPending parent total.val
  exact {val:=stored.val,trace:=offset.trace++old.trace++total.trace++stored.trace}
@[simp] theorem addParent_cost (input : RetainedMSTSelectionInput G T root capacity live) (state : State input)
    (v : Fin G.n) (code residual : ℕ)
    (same : code=(match (rootedOfTree T root).parent v with | none=>0 | some p=>p.val+1))
    (positive : 0<code) : (addParent input state v code residual same positive).cost=10 :=by
  unfold addParent
  simp only [Comp.cost,List.length_append]
  change 1+(readRetainedScalar _ _ _).cost+1+(State.setPending _ _ _).cost=10
  rw [readRetainedScalar_cost,State.setPending_cost]

/-- Visit one already selected vertex of the actual reverse parent order. -/
def step (input : RetainedMSTSelectionInput G T root capacity live) (blockWord : ℕ)
    (state : State input) (v : Fin G.n) : Comp (State input) :=
  Comp.bind (readRetainedScalar state.pending state.pending_owned v) fun size =>
  Comp.bind (Comp.emit .wordCmp (decide (blockWord≤size))) fun large =>
  Comp.bind (state.setMarked v large) fun next =>
  Comp.bind (selectResidual large size) fun residual =>
  (input.readParentCode v).bindCertified fun code code_eq =>
  Comp.bind (Comp.wordZeroGuard code) fun guard =>
    if h : guard.val=true then Comp.pure next else
      have positive : 0<code :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply h
        rw [guard.property,zero]
        rfl
      addParent input next v code residual (code_eq.trans (input.readParentCode_spec v)) positive

 theorem step_cost (input : RetainedMSTSelectionInput G T root capacity live) (blockWord : ℕ)
    (state : State input) (v : Fin G.n) : (step input blockWord state v).cost≤27 :=by
  unfold step
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,readRetainedScalar_cost,State.setMarked_cost,
    selectResidual_cost,Comp.bindCertified_cost,RetainedMSTSelectionInput.readParentCode_cost,Comp.wordZeroGuard_cost]
  split <;> simp only [Comp.pure_cost,addParent_cost] <;> omega

end SSSP.Local.RetainedOwnerResidual
