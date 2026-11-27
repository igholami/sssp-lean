import SSSP.Primitives.RetainedTraversalEnqueueValues
import SSSP.Model.ControlPrimitives

/-! Start a traversal component using an actual source ID and loaded component
code. Nil parent/edge/depth words are explicitly produced once and stored by
the same charged enqueue routine as ordinary discoveries. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

@[inline] def startComponent (state : RetainedTraversalState G layout) (source : Fin G.n)
    (code : ℕ) (positive : 0 < code) (fits : code ≤ G.n)
    (unseen : state.owner.cells[source.val]'(by rw [state.owner.size_eq];exact source.isLt) = 0) :
    Comp (RetainedTraversalState G layout) :=by
  let zero:=Comp.wordAdd 0 0
  let run:=state.enqueue source code zero.val zero.val zero.val positive fits
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) unseen
  exact ⟨run.val,zero.trace++run.trace⟩

 theorem startComponent_cost (state : RetainedTraversalState G layout) (source : Fin G.n)
    (code : ℕ) (positive : 0 < code) (fits : code ≤ G.n)
    (unseen : state.owner.cells[source.val]'(by rw [state.owner.size_eq];exact source.isLt) = 0) :
    (state.startComponent source code positive fits unseen).cost=22 :=by
  unfold startComponent
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.wordAdd_cost,Comp.wordAdd_val,enqueue_cost]

@[inline] def startSingleSource (state : RetainedTraversalState G layout) (source : Fin G.n)
    (unseen : state.owner.cells[source.val]'(by rw [state.owner.size_eq];exact source.isLt) = 0) :
    Comp (RetainedTraversalState G layout) :=by
  let one:=Comp.wordAdd 0 1
  have positive : 0 < one.val :=by change 0 < 1;decide
  have fits : one.val ≤ G.n :=by have h:=source.isLt;change 1 ≤ G.n;omega
  let run:=state.startComponent source one.val positive fits unseen
  exact ⟨run.val,one.trace++run.trace⟩

 theorem startSingleSource_cost (state : RetainedTraversalState G layout) (source : Fin G.n)
    (unseen : state.owner.cells[source.val]'(by rw [state.owner.size_eq];exact source.isLt) = 0) :
    (state.startSingleSource source unseen).cost=23 :=by
  unfold startSingleSource
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.wordAdd_cost,startComponent_cost]
end SSSP.Primitives.RetainedTraversalState
