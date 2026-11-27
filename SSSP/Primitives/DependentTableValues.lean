import SSSP.Primitives.DependentTable

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

theorem populateDependentTable_val
    {b : ℕ} {β : Fin b → Type} (build : (B : Fin b) → Comp (β B))
    (todo : List (Fin b)) (cache : DependentTableStore β) (B : Fin b) :
    (populateDependentTable build todo cache).val B =
      if B ∈ todo then some (build B).val else cache B := by
  induction todo generalizing cache with
  | nil => simp [populateDependentTable]
  | cons C rest ih =>
    simp only [populateDependentTable, Comp.bind_val', Comp.emit_val, ih]
    by_cases hr : B ∈ rest
    · simp [hr]
    · by_cases he : B = C
      · subst C; simp [hr]
      · simp [hr, he, Function.update_of_ne he]

@[simp] theorem buildDependentTable_val
    {b : ℕ} {β : Fin b → Type} (build : (B : Fin b) → Comp (β B)) (B : Fin b) :
    (buildDependentTable build).val B = (build B).val := by
  simp [buildDependentTable, populateDependentTable_val]

end SSSP.Primitives
