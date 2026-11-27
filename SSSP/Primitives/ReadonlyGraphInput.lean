import SSSP.Model.Graph
import SSSP.Primitives.RetainedScalarArray

/-! Input representation at the algorithm boundary. These are supplied input
cells and already loaded count/descriptor registers, not arrays constructed
from graph callbacks by a zero-cost adapter. Computed graphs must construct
and retain their own columns. The caller keeps all input spans live while any
of these readers can still be called. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure ReadonlyGraphInput (capacity : ℕ) (G : Multigraph) (live : List (ScalarSpan capacity)) where
  arena : ScalarArena capacity
  nWord : ℕ
  mWord : ℕ
  nWord_eq : nWord=G.n
  mWord_eq : mWord=G.m
  node_bound : nWord≤capacity
  edge_bound : mWord≤capacity
  source : RetainedScalarArray capacity (Fin G.n) G.m
  target : RetainedScalarArray capacity (Fin G.n) G.m
  weight : RetainedScalarArray capacity ℝ G.m
  source_owned : ScalarArrayOwnership live source
  target_owned : ScalarArrayOwnership live target
  weight_owned : ScalarArrayOwnership live weight
  bounded : ∀span∈live,span.limit≤arena.cursor
  disjoint : live.Pairwise ScalarSpan.Disjoint
  columns_disjoint : [source.span,target.span,weight.span].Pairwise ScalarSpan.Disjoint
  source_spec : ∀e : Fin G.m,source.cells[e.val]'(by rw [source.size_eq];exact e.isLt)=G.u e
  target_spec : ∀e : Fin G.m,target.cells[e.val]'(by rw [target.size_eq];exact e.isLt)=G.v e
  weight_spec : ∀e : Fin G.m,weight.cells[e.val]'(by rw [weight.size_eq];exact e.isLt)=G.w e

namespace ReadonlyGraphInput
variable {capacity : ℕ} {G : Multigraph} {live : List (ScalarSpan capacity)}

@[inline] def readNodeCount (input : ReadonlyGraphInput capacity G live) : Comp ℕ :=
  Comp.emit .wordAdd (input.nWord+0)
@[inline] def readEdgeCount (input : ReadonlyGraphInput capacity G live) : Comp ℕ :=
  Comp.emit .wordAdd (input.mWord+0)
@[inline] def readSource (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) : Comp (Fin G.n) :=
  readRetainedScalar input.source input.source_owned e
@[inline] def readTarget (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) : Comp (Fin G.n) :=
  readRetainedScalar input.target input.target_owned e
@[inline] def readWeight (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) : Comp ℝ :=
  readRetainedScalar input.weight input.weight_owned e

@[simp] theorem readNodeCount_val (input : ReadonlyGraphInput capacity G live) :
    input.readNodeCount.val=G.n :=by simp only [readNodeCount,Comp.emit_val,Nat.add_zero,input.nWord_eq]
@[simp] theorem readEdgeCount_val (input : ReadonlyGraphInput capacity G live) :
    input.readEdgeCount.val=G.m :=by simp only [readEdgeCount,Comp.emit_val,Nat.add_zero,input.mWord_eq]
@[simp] theorem readNodeCount_cost (input : ReadonlyGraphInput capacity G live) : input.readNodeCount.cost=1 :=rfl
@[simp] theorem readEdgeCount_cost (input : ReadonlyGraphInput capacity G live) : input.readEdgeCount.cost=1 :=rfl
@[simp] theorem readSource_val (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) :
    (input.readSource e).val=G.u e :=by rw [readSource,readRetainedScalar_val];exact input.source_spec e
@[simp] theorem readTarget_val (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) :
    (input.readTarget e).val=G.v e :=by rw [readTarget,readRetainedScalar_val];exact input.target_spec e
@[simp] theorem readWeight_val (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) :
    (input.readWeight e).val=G.w e :=by rw [readWeight,readRetainedScalar_val];exact input.weight_spec e
@[simp] theorem readSource_cost (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) :
    (input.readSource e).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readTarget_cost (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) :
    (input.readTarget e).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readWeight_cost (input : ReadonlyGraphInput capacity G live) (e : Fin G.m) :
    (input.readWeight e).cost=4 :=readRetainedScalar_cost _ _ _

/-- Administrative aliases preserve the supplied columns when actual caller
allocation extends the inventory. No input cells are copied or synthesized. -/
@[inline] def extend {α : Type} {n : ℕ} (input : ReadonlyGraphInput capacity G live)
    (allocation : RetainedScalarAllocation α n input.arena live) :
    ReadonlyGraphInput capacity G (allocation.table.span::live) := {
  arena:=allocation.after
  nWord:=input.nWord
  mWord:=input.mWord
  nWord_eq:=input.nWord_eq
  mWord_eq:=input.mWord_eq
  node_bound:=input.node_bound
  edge_bound:=input.edge_bound
  source:=input.source
  target:=input.target
  weight:=input.weight
  source_owned:=allocation.preserveOwnership input.source input.source_owned
  target_owned:=allocation.preserveOwnership input.target input.target_owned
  weight_owned:=allocation.preserveOwnership input.weight input.weight_owned
  bounded:=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact le_of_eq allocation.cursor_eq.symm
    · have prior:=allocation.old_before span old
      have payload:=allocation.table.span.payload_eq
      have limit:=allocation.table.span.limit_eq
      rw [allocation.cursor_eq]
      omega
  disjoint:=allocation.owned.2
  columns_disjoint:=input.columns_disjoint
  source_spec:=input.source_spec
  target_spec:=input.target_spec
  weight_spec:=input.weight_spec }

end ReadonlyGraphInput
end SSSP.Primitives
