import SSSP.Primitives.RetainedSingleSourceTraversal

/-! Concrete traversal predicates. Every edge test reads its actual retained
cell or weight and uses a charged comparison; these are the instantiations
for ordinary, selected-tree and zero-edge traversals. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def traversalEveryEdge {G : Multigraph} (_ _ : Fin G.n) (_ : Fin G.m) : Comp Bool :=
  Comp.wordEq 0 0

@[simp] theorem traversalEveryEdge_cost {G : Multigraph} (u v : Fin G.n) (edge : Fin G.m) :
    (traversalEveryEdge u v edge).cost=1 :=rfl
@[simp] theorem traversalEveryEdge_val {G : Multigraph} (u v : Fin G.n) (edge : Fin G.m) :
    (traversalEveryEdge u v edge).val=true :=rfl

@[inline] def traversalSelectedEdge {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (selected : RetainedScalarArray capacity Bool G.m)
    (owned : ScalarArrayOwnership live selected) (_ _ : Fin G.n) (edge : Fin G.m) : Comp Bool :=
  readRetainedScalar selected owned edge

@[simp] theorem traversalSelectedEdge_cost {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (selected : RetainedScalarArray capacity Bool G.m)
    (owned : ScalarArrayOwnership live selected) (u v : Fin G.n) (edge : Fin G.m) :
    (traversalSelectedEdge selected owned u v edge).cost=4 :=readRetainedScalar_cost _ _ _

@[simp] theorem traversalSelectedEdge_val {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (selected : RetainedScalarArray capacity Bool G.m)
    (owned : ScalarArrayOwnership live selected) (u v : Fin G.n) (edge : Fin G.m) :
    (traversalSelectedEdge selected owned u v edge).val=selected.cells[edge.val]'
      (by rw [selected.size_eq];exact edge.isLt) :=readRetainedScalar_val _ _ _

@[inline] noncomputable def traversalZeroEdge {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (_ _ : Fin G.n) (edge : Fin G.m) : Comp Bool :=
  Comp.bind (input.readWeight edge) fun weight=>
    Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero=>Comp.realLe weight zero

@[simp] theorem traversalZeroEdge_cost {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (u v : Fin G.n) (edge : Fin G.m) : (traversalZeroEdge input u v edge).cost=6 :=by
  simp [traversalZeroEdge,Comp.bind_cost',Comp.realLe_cost]

 theorem traversalZeroEdge_val {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (u v : Fin G.n) (edge : Fin G.m) : (traversalZeroEdge input u v edge).val=true ↔ G.w edge=0 :=by
  change decide ((input.readWeight edge).val ≤ 0)=true ↔ G.w edge=0
  rw [ReadonlyGraphInput.readWeight_val]
  simp only [decide_eq_true_eq]
  exact ⟨fun upper=>le_antisymm upper (G.w_nonneg edge),fun equal=>by rw [equal]⟩
end SSSP.Primitives
