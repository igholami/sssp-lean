import SSSP.Primitives.RetainedTraversalRowFrame

/-! Connect the actual per-row scalar reads to the row frame, preserving the
same returned state and full trace. The three parameters remain registers. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure PreparedRetainedTraversalRow {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (layout : RetainedTraversalLayout capacity G.n prior) (current : Fin G.n) where
  params : RetainedTraversalRowParams current
  frame : RetainedTraversalRowFrame layout current params

namespace RetainedTraversalState
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

@[inline] def prepareRow (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    Comp (PreparedRetainedTraversalRow layout current) :=
  let cached:=state.cacheRowParams current seen
  ⟨⟨cached.val.val,⟨state,cached.val.property.1.symm,cached.val.property.2.1.symm,cached.val.property.2.2⟩⟩,cached.trace⟩

 theorem prepareRow_cost (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    (state.prepareRow current seen).cost=10 :=state.cacheRowParams_cost current seen

@[simp] theorem prepareRow_state (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    (state.prepareRow current seen).val.frame.state=state :=rfl
end RetainedTraversalState
end SSSP.Primitives
