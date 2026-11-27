import SSSP.Primitives.RetainedTraversalRowParams
import SSSP.Primitives.RetainedTraversalEnqueueValues

/-! A row carries current columns plus three cached scalar parameters. Source
code/depth preservation is erased; no old mutable snapshot is retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedTraversalRowFrame {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (layout : RetainedTraversalLayout capacity G.n prior)
    (current : Fin G.n) (params : RetainedTraversalRowParams current) where
  state : RetainedTraversalState G layout
  owner_eq : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt)=params.code
  depth_eq : state.depth.cells[current.val]'(by rw [state.depth.size_eq];exact current.isLt)+1=params.depthWord
  room : params.depthWord ≤ state.queue.written

namespace RetainedTraversalRowFrame
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

@[inline] def enqueueNeighbor (frame : RetainedTraversalRowFrame layout current params)
    (neighbor : Fin G.n) (edge : Fin G.m)
    (unseen : frame.state.owner.cells[neighbor.val]'(by rw [frame.state.owner.size_eq];exact neighbor.isLt)=0) :
    Comp (RetainedTraversalRowFrame layout current params) :=by
  let edgeCode:=Comp.wordAdd edge.val 1
  have parentBound : params.parentCode ≤ G.n :=by rw [params.parent_eq];omega
  have edgeBound : edgeCode.val ≤ G.m :=by change edge.val+1 ≤ G.m;omega
  let run:=frame.state.enqueue neighbor params.code params.parentCode edgeCode.val params.depthWord
    params.code_positive params.code_bound parentBound edgeBound frame.room unseen
  have different : neighbor≠current :=by
    intro same
    subst neighbor
    rw [frame.owner_eq] at unseen
    exact (Nat.ne_of_gt params.code_positive) unseen
  refine ⟨⟨run.val,?_,?_,?_⟩,edgeCode.trace++run.trace⟩
  · rw [RetainedTraversalState.enqueue_owner,writeRetainedScalar_other _ _ _ _ _ different]
    exact frame.owner_eq
  · rw [RetainedTraversalState.enqueue_depth,writeRetainedScalar_other _ _ _ _ _ different]
    exact frame.depth_eq
  · rw [RetainedTraversalState.enqueue_written]
    exact frame.room.trans (Nat.le_succ _)

 theorem enqueueNeighbor_cost (frame : RetainedTraversalRowFrame layout current params)
    (neighbor : Fin G.n) (edge : Fin G.m)
    (unseen : frame.state.owner.cells[neighbor.val]'(by rw [frame.state.owner.size_eq];exact neighbor.isLt)=0) :
    (frame.enqueueNeighbor neighbor edge unseen).cost=22 :=by
  unfold enqueueNeighbor
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.wordAdd_cost,RetainedTraversalState.enqueue_cost]

 theorem enqueueNeighbor_head (frame : RetainedTraversalRowFrame layout current params)
    (neighbor : Fin G.n) (edge : Fin G.m)
    (unseen : frame.state.owner.cells[neighbor.val]'(by rw [frame.state.owner.size_eq];exact neighbor.isLt)=0) :
    (frame.enqueueNeighbor neighbor edge unseen).val.state.headWord=frame.state.headWord :=rfl

 theorem enqueueNeighbor_written (frame : RetainedTraversalRowFrame layout current params)
    (neighbor : Fin G.n) (edge : Fin G.m)
    (unseen : frame.state.owner.cells[neighbor.val]'(by rw [frame.state.owner.size_eq];exact neighbor.isLt)=0) :
    (frame.enqueueNeighbor neighbor edge unseen).val.state.queue.written=frame.state.queue.written+1 :=rfl
end RetainedTraversalRowFrame
end SSSP.Primitives
