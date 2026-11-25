import SSSP.Primitives.SearchSelect
import SSSP.Primitives.DirectedAdjacency
import SSSP.Local.OwnerDecomposition

/-! Parent-first propagation of owner labels from explicitly retained anchors. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

noncomputable def ownerLabelStep {n : ℕ} (parent : Fin n → Option (Fin n))
    (anchor : Fin n → Bool) (v : Fin n) (labels : Fin n → Fin n) : Comp (Fin n → Fin n) :=
  Comp.bind (Comp.emit .arrayRead (anchor v)) fun anchored =>
    if anchored then Comp.emit .arrayWrite (Function.update labels v v)
    else Comp.bind (Comp.emit .arrayRead (parent v)) fun p =>
      match p with
      | none => Comp.emit .arrayWrite (Function.update labels v v)
      | some p => Comp.bind (Comp.emit .arrayRead (labels p)) fun label =>
          Comp.emit .arrayWrite (Function.update labels v label)

theorem ownerLabelStep_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (anchor : Fin n → Bool) (v : Fin n) (labels : Fin n → Fin n) :
    (ownerLabelStep parent anchor v labels).cost ≤ 4 := by
  simp only [ownerLabelStep, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  cases anchor v <;> cases parent v <;> simp [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]

noncomputable def ownerLabelLoop {n : ℕ} (parent : Fin n → Option (Fin n))
    (anchor : Fin n → Bool) : List (Fin n) → (Fin n → Fin n) → Comp (Fin n → Fin n)
  | [], labels => Comp.pure labels
  | v :: rest, labels => Comp.bind (ownerLabelStep parent anchor v labels)
      (ownerLabelLoop parent anchor rest)

theorem ownerLabelLoop_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (anchor : Fin n → Bool) (order : List (Fin n)) (labels : Fin n → Fin n) :
    (ownerLabelLoop parent anchor order labels).cost ≤ 4 * order.length := by
  induction order generalizing labels with
  | nil => simp [ownerLabelLoop]
  | cons v rest ih =>
    have hs := ownerLabelStep_cost parent anchor v labels
    have hr := ih (ownerLabelStep parent anchor v labels).val
    simp only [ownerLabelLoop, Comp.bind_cost', List.length_cons]
    omega

theorem ownerLabelLoop_correct {n : ℕ} (parent : Fin n → Option (Fin n))
    (anchor : Fin n → Bool) (target : Fin n → Fin n)
    (hanchor : ∀ v, anchor v = true → target v = v)
    (hroot : ∀ v, parent v = none → target v = v)
    (hparent : ∀ v p, anchor v = false → parent v = some p → target v = target p)
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    ∀ (order : List (Fin n)) (labels : Fin n → Fin n),
      order.Pairwise (fun a b => rank a < rank b) →
      (∀ x, x ∉ order → labels x = target x) →
      (ownerLabelLoop parent anchor order labels).val = target := by
  intro order
  induction order with
  | nil => intro labels hsort hprev; funext x; exact hprev x (by simp)
  | cons v rest ih =>
    intro labels hsort hprev
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
    have hpar : ∀ p, parent v = some p → labels p = target p := by
      intro p hp
      apply hprev p
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have hh := hrank p p hp; omega
      · have hh := hrank v p hp
        have hh' := hhead p hm
        omega
    simp only [ownerLabelLoop, Comp.bind_val']
    apply ih _ htail
    intro x hx
    cases ha : anchor v with
    | true =>
      simp only [ownerLabelStep, Comp.bind_val', Comp.emit_val, ha, ↓reduceIte]
      by_cases heq : x = v
      · subst x; simpa only [Function.update_self] using (hanchor v ha).symm
      · rw [Function.update_of_ne heq]
        exact hprev x (by simp [heq, hx])
    | false =>
      cases hp : parent v with
      | none =>
        simp only [ownerLabelStep, Comp.bind_val', Comp.emit_val, ha, Bool.false_eq_true,
          ↓reduceIte, hp]
        by_cases heq : x = v
        · subst x; simpa only [Function.update_self] using (hroot v hp).symm
        · rw [Function.update_of_ne heq]
          exact hprev x (by simp [heq, hx])
      | some p =>
        simp only [ownerLabelStep, Comp.bind_val', Comp.emit_val, ha, Bool.false_eq_true,
          ↓reduceIte, hp]
        by_cases heq : x = v
        · subst x; rw [Function.update_self, hpar p hp]; exact (hparent v p ha hp).symm
        · rw [Function.update_of_ne heq]
          exact hprev x (by simp [heq, hx])

end SSSP.Local
