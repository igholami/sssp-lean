import SSSP.Local.RetainedOwnerStateExtension
import SSSP.Primitives.RetainedScalarTransport

/-! Physical Steiner-degree accumulation. A tree edge is active exactly when
its child subtree has some, but not all, marked vertices. Both endpoint degree
cells are then incremented. All tests use returned word-register values. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure DegreeState (input : RetainedMSTSelectionInput G T root capacity live) where
  values : State input
  degree : RetainedScalarArray capacity ℕ G.n
  degree_owned : ScalarArrayOwnership live degree
  all_disjoint : [degree.span,values.marked.span,values.pending.span,input.graph.source.span,input.graph.target.span,
    input.graph.weight.span,input.selected.span,input.flags.span,input.parentCode.span,input.parentEdge.span,
    input.depth.span,input.order.span].Pairwise ScalarSpan.Disjoint

namespace DegreeState
variable {input : RetainedMSTSelectionInput G T root capacity live}

@[inline] def fromAllocation {length : ℕ} (state : State input)
    (allocation : RetainedScalarAllocation ℕ length input.graph.arena live) (same : length=G.n) :
    DegreeState (input.extend allocation) := {
  values:=state.extend allocation
  degree:=allocation.table.castLength same
  degree_owned:=RetainedScalarArray.castLength_owned _ _ allocation.owned
  all_disjoint:=by
    change ((allocation.table.castLength same).span::[state.marked.span,state.pending.span,input.graph.source.span,
      input.graph.target.span,input.graph.weight.span,input.selected.span,input.flags.span,input.parentCode.span,
      input.parentEdge.span,input.depth.span,input.order.span]).Pairwise ScalarSpan.Disjoint
    rw [RetainedScalarArray.castLength_span]
    apply List.pairwise_cons.mpr
    refine ⟨?_,state.all_disjoint⟩
    intro span member
    exact Or.inr (allocation.old_before span (State.columns_mem input state span member)) }

@[inline] def increment (state : DegreeState input) (v : Fin G.n) : Comp (DegreeState input) :=by
  let old:=readRetainedScalar state.degree state.degree_owned v
  let next:=Comp.emit .wordAdd (old.val+1)
  let stored:=writeRetainedScalar state.degree state.degree_owned v next.val
  exact {
    val:={
      values:=state.values
      degree:=stored.val
      degree_owned:=writeRetainedScalar_owned state.degree state.degree_owned v next.val
      all_disjoint:=by simpa only [stored,writeRetainedScalar_span] using state.all_disjoint }
    trace:=old.trace++next.trace++stored.trace }

@[simp] theorem increment_cost (state : DegreeState input) (v : Fin G.n) : (state.increment v).cost=9 :=by
  unfold increment
  simp only [Comp.cost,List.length_append]
  change (readRetainedScalar state.degree state.degree_owned v).cost+1+(writeRetainedScalar _ _ _ _).cost=9
  rw [readRetainedScalar_cost,writeRetainedScalar_cost]
@[simp] theorem increment_values (state : DegreeState input) (v : Fin G.n) :
    (state.increment v).val.values=state.values :=rfl
end DegreeState

private theorem parentCodeBound (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n)
    (code : ℕ) (same : code=(input.readParentCode v).val) : code≤G.n :=by
  rw [input.readParentCode_spec v] at same
  cases parent : (rootedOfTree T root).parent v with
  | none=>rw [parent] at same;change code=0 at same;omega
  | some p=>rw [parent] at same;change code=p.val+1 at same;have:=p.isLt;omega

@[inline] def incrementParentDegree (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v : Fin G.n) (code : ℕ)
    (same : code=(input.readParentCode v).val) (positive : 0<code) : Comp (DegreeState input) :=
  (Comp.emit .wordSub (code-1)).bindCertified fun parent previous =>
    have bound : parent<G.n :=by
      have h:=parentCodeBound input v code same
      simp only [Comp.emit_val] at previous
      omega
    state.increment ⟨parent,bound⟩

@[simp] theorem incrementParentDegree_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v : Fin G.n) (code : ℕ)
    (same : code=(input.readParentCode v).val) (positive : 0<code) :
    (incrementParentDegree input state v code same positive).cost=10 :=by
  simp only [incrementParentDegree,Comp.bindCertified_cost,Comp.emit_cost,DegreeState.increment_cost]

@[inline] def steinerDegreeStep (input : RetainedMSTSelectionInput G T root capacity live)
    (totalMarks : ℕ) (state : DegreeState input) (v : Fin G.n) : Comp (DegreeState input) :=
  (input.readParentCode v).bindCertified fun code same =>
  Comp.bind (Comp.wordZeroGuard code) fun rootGuard =>
    if atRoot : rootGuard.val=true then Comp.pure state else
      have positive : 0<code :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply atRoot
        rw [rootGuard.property,zero]
        rfl
      Comp.bind (readRetainedScalar state.values.pending state.values.pending_owned v) fun count =>
      Comp.bind (Comp.wordZeroGuard count) fun countGuard =>
        if countGuard.val then Comp.pure state else
          Comp.bind (Comp.emit .wordCmp (decide (count<totalMarks))) fun proper =>
          Comp.bind (Comp.branchValue proper) fun active =>
            if active then
              Comp.bind (state.increment v) fun next =>incrementParentDegree input next v code same positive
            else Comp.pure state

 theorem steinerDegreeStep_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (totalMarks : ℕ) (state : DegreeState input) (v : Fin G.n) :
    (steinerDegreeStep input totalMarks state v).cost≤33 :=by
  unfold steinerDegreeStep
  simp only [Comp.bindCertified_cost,RetainedMSTSelectionInput.readParentCode_cost,Comp.bind_cost',
    Comp.wordZeroGuard_cost]
  split
  · simp only [Comp.pure_cost];omega
  · simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.wordZeroGuard_cost]
    split
    · simp only [Comp.pure_cost];omega
    · simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.branchValue_cost,Comp.branchValue_val]
      split <;> simp only [Comp.bind_cost',DegreeState.increment_cost,incrementParentDegree_cost,Comp.pure_cost] <;> omega

end SSSP.Local.RetainedOwnerResidual
