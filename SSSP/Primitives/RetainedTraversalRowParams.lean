import SSSP.Primitives.RetainedTraversalQueueRead

/-! Cache the component code, parent code and child depth once per dequeued
vertex. Every produced scalar comes from an addressed read or charged add. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedTraversalRowParams {n : ℕ} (current : Fin n) where
  code : ℕ
  parentCode : ℕ
  depthWord : ℕ
  code_positive : 0 < code
  code_bound : code ≤ n
  parent_eq : parentCode = current.val+1
  depth_bound : depthWord ≤ n

namespace RetainedTraversalState
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

@[inline] def cacheRowParams (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    Comp {params : RetainedTraversalRowParams current //
      params.code=state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ∧
      params.depthWord=state.depth.cells[current.val]'(by rw [state.depth.size_eq];exact current.isLt)+1 ∧
      params.depthWord ≤ state.queue.written} :=by
  let owner:=readRetainedScalar state.owner state.owner_owned current
  let depth:=readRetainedScalar state.depth state.depth_owned current
  let parentCode:=Comp.wordAdd current.val 1
  let nextDepth:=Comp.wordAdd depth.val 1
  have ownerEq : owner.val=state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) :=
    readRetainedScalar_val state.owner state.owner_owned current
  have depthEq : depth.val=state.depth.cells[current.val]'(by rw [state.depth.size_eq];exact current.isLt) :=
    readRetainedScalar_val state.depth state.depth_owned current
  have nextLe : nextDepth.val ≤ state.queue.written :=by
    have old:=state.depth_bound current seen
    simp only [nextDepth,Comp.wordAdd_val,depthEq]
    omega
  refine ⟨⟨{
    code:=owner.val
    parentCode:=parentCode.val
    depthWord:=nextDepth.val
    code_positive:=by rw [ownerEq];exact Nat.pos_of_ne_zero seen
    code_bound:=by rw [ownerEq];exact state.owner_bound current
    parent_eq:=rfl
    depth_bound:=nextLe.trans state.queue.written_le},ownerEq,?_,nextLe⟩,
    owner.trace++depth.trace++parentCode.trace++nextDepth.trace⟩
  simp only [nextDepth,Comp.wordAdd_val,depthEq]

 theorem cacheRowParams_cost (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    (state.cacheRowParams current seen).cost=10 :=by
  unfold cacheRowParams
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,readRetainedScalar_cost,Comp.wordAdd_cost]
end RetainedTraversalState
end SSSP.Primitives
