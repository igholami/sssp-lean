import SSSP.Primitives.TreeQueries
import SSSP.Primitives.RetainedScalarArray
import SSSP.Model.ControlPrimitives

/-! Signed register distances in the selected forest.

All computed differences remain pairs. The real denotation below occurs only
in correctness statements; no runtime branch, register operation, or address
reads that denotation. Input root distances are already retained real cells.
-/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

noncomputable def registerForestDistance {capacity n : ℕ} {F : RootedForest n} {live : List (ScalarSpan capacity)}
    (index : TreeQueryIndex F) (rootDistance : RetainedScalarArray capacity ℝ n) (ownership : ScalarArrayOwnership live rootDistance) (x y : Fin n) :
    Comp Comp.SignedReal :=
  Comp.bind (Comp.emit .call ()) fun _ =>
  Comp.bind (index.queryLCA x y) fun ancestor =>
  Comp.bind (Comp.emit .branch ancestor) fun ancestor =>
    match ancestor with
    | none =>
      Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
      Comp.bind (Comp.emit .realCopy zero) fun otherZero =>
        Comp.pure (zero, otherZero)
    | some w =>
      Comp.bind (readRetainedScalar rootDistance ownership x) fun dx =>
      Comp.bind (readRetainedScalar rootDistance ownership y) fun dy =>
      Comp.bind (readRetainedScalar rootDistance ownership w) fun dw =>
      Comp.bind (Comp.emit .call ()) fun _ =>
        Comp.signedAdd (dx, dw) (dy, dw)

theorem registerForestDistance_value {capacity n : ℕ} {F : RootedForest n} {live : List (ScalarSpan capacity)}
    (index : TreeQueryIndex F) (rootDistance : RetainedScalarArray capacity ℝ n) (ownership : ScalarArrayOwnership live rootDistance) (x y : Fin n) :
    (registerForestDistance index rootDistance ownership x y).val.val =
      match (index.queryLCA x y).val with
      | none => 0
      | some w => (rootDistance.cells[x.val]'(by rw [rootDistance.size_eq]; exact x.isLt) - rootDistance.cells[w.val]'(by rw [rootDistance.size_eq]; exact w.isLt)) +
          (rootDistance.cells[y.val]'(by rw [rootDistance.size_eq]; exact y.isLt) - rootDistance.cells[w.val]'(by rw [rootDistance.size_eq]; exact w.isLt)) := by
  unfold registerForestDistance
  simp only [Comp.bind_val', Comp.emit_val, readRetainedScalar_val]
  cases (index.queryLCA x y).val with
  | none => simp [Comp.SignedReal.val]
  | some w =>
      simp only [Comp.bind_val', Comp.emit_val, readRetainedScalar_val]
      exact Comp.signedAdd_val _ _

theorem registerForestDistance_cost {capacity n : ℕ} {F : RootedForest n} {live : List (ScalarSpan capacity)}
    (index : TreeQueryIndex F) (rootDistance : RetainedScalarArray capacity ℝ n) (ownership : ScalarArrayOwnership live rootDistance) (x y : Fin n) :
    (registerForestDistance index rootDistance ownership x y).cost ≤
      (index.queryLCA x y).cost + 17 := by
  unfold registerForestDistance
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  cases (index.queryLCA x y).val <;>
    simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.pure_cost,
      Comp.signedAdd_cost, readRetainedScalar_cost] <;> omega

/-- Subtraction of two retained signed register values without decoding either
one to a real register. Reusing the two exchanged components is an alias, not
a fresh stored copy; the two additions produce the returned registers. -/
noncomputable def registerDifference (a b : Comp.SignedReal) : Comp Comp.SignedReal :=
  Comp.bind (Comp.emit .call ()) fun _ => Comp.signedAdd a (b.2, b.1)

theorem registerDifference_value (a b : Comp.SignedReal) :
    (registerDifference a b).val.val = a.val - b.val := by
  change (Comp.signedAdd a (b.2, b.1)).val.val = a.val - b.val
  rw [Comp.signedAdd_val]
  dsimp only [Comp.SignedReal.val]
  ring

theorem registerDifference_cost (a b : Comp.SignedReal) :
    (registerDifference a b).cost = 3 := by
  simp only [registerDifference, Comp.bind_cost', Comp.emit_cost,
    Comp.signedAdd_cost]

end SSSP.Evaluation
