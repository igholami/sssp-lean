import SSSP.Outer.BottleneckPropagation

/-! Actual pointwise maximum arrays, shared by local and outer sweeps. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def buildMaxTableAux {n : ℕ} (a b0 : Fin n → WithTop ℝ) :
    List (Fin n) → Comp (Fin n → WithTop ℝ)
  | [] => Comp.emitN .arrayWrite n (fun _ => ⊤)
  | x :: xs =>
      Comp.bind (buildMaxTableAux a b0 xs) fun table =>
      Comp.bind (Comp.emit .arrayRead (a x)) fun ax =>
      Comp.bind (Comp.emit .arrayRead (b0 x)) fun bx =>
      Comp.bind (compWithTopMax ax bx) fun value =>
        Comp.emit .arrayWrite (Function.update table x value)

 theorem buildMaxTableAux_val {n : ℕ} (a b0 : Fin n → WithTop ℝ)
    (xs : List (Fin n)) (y : Fin n) :
    (buildMaxTableAux a b0 xs).val y = if y ∈ xs then max (a y) (b0 y) else ⊤ := by
  induction xs with
  | nil => simp [buildMaxTableAux, Comp.emitN_val]
  | cons x xs ih =>
    simp only [buildMaxTableAux, Comp.bind_val', Comp.emit_val, compWithTopMax_val]
    by_cases he : y = x
    · subst y; simp only [Function.update_self, List.mem_cons_self, ↓reduceIte]
    · rw [Function.update_of_ne he, ih]
      simp only [List.mem_cons, he, false_or]

 theorem buildMaxTableAux_cost {n : ℕ} (a b0 : Fin n → WithTop ℝ) (xs : List (Fin n)) :
    (buildMaxTableAux a b0 xs).cost = n + 6 * xs.length := by
  induction xs with
  | nil => simp [buildMaxTableAux]
  | cons x xs ih =>
    simp only [buildMaxTableAux, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
      compWithTopMax_cost, ih, List.length_cons]
    omega

noncomputable def buildCertifiedMaxTable {n : ℕ} (a b0 : Fin n → WithTop ℝ) :
    Comp {f : Fin n → WithTop ℝ // ∀ i, f i = max (a i) (b0 i)} :=
  ⟨⟨(buildMaxTableAux a b0 (List.finRange n)).val, by
    intro i; rw [buildMaxTableAux_val]; simp only [List.mem_finRange, ↓reduceIte]⟩,
    (buildMaxTableAux a b0 (List.finRange n)).trace⟩

theorem buildCertifiedMaxTable_cost {n : ℕ} (a b0 : Fin n → WithTop ℝ) :
    (buildCertifiedMaxTable a b0).cost = 7 * n := by
  change (buildMaxTableAux a b0 (List.finRange n)).cost = _
  rw [buildMaxTableAux_cost, List.length_finRange]
  omega


end SSSP.Outer
