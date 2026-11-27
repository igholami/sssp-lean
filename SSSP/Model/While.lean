import SSSP.Model.CostModel
import Mathlib.Tactic

/-! Explicit while loops with an erased termination proof. The natural-valued
measure is mentioned only in the proof of termination, never by the loop body. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Model.Comp
variable {α β : Type}

noncomputable def whileWF (step : α→Comp (β⊕α)) (measure : α→ℕ)
    (progress : ∀s t,(step s).val=.inr t →measure t<measure s) (state : α) : Comp β :=
  let entry := emit .call ()
  let one := step state
  let dispatch := emit .branch one.val
  match hs : dispatch.val with
  | .inl result =>⟨result,entry.trace++one.trace++dispatch.trace⟩
  | .inr next =>
    let recur := emit .call ()
    let rest := whileWF step measure progress next
    ⟨rest.val,entry.trace++one.trace++dispatch.trace++recur.trace++rest.trace⟩
termination_by measure state
decreasing_by exact progress state next hs

def whileFuel (step : α→Comp (β⊕α)) (zero : α→Comp β) : ℕ→α→Comp β
  | 0,state =>zero state
  | fuel+1,state =>
    let entry := emit .call ()
    let one := step state
    let dispatch := emit .branch one.val
    match dispatch.val with
    | .inl result =>⟨result,entry.trace++one.trace++dispatch.trace⟩
    | .inr next =>
      let recur := emit .call ()
      let rest := whileFuel step zero fuel next
      ⟨rest.val,entry.trace++one.trace++dispatch.trace++recur.trace++rest.trace⟩

theorem whileFuel_eq_whileWF (step : α→Comp (β⊕α)) (zero : α→Comp β) (measure : α→ℕ)
    (progress : ∀s t,(step s).val=.inr t →measure t<measure s) :
    ∀fuel state,measure state+1≤fuel →whileFuel step zero fuel state=whileWF step measure progress state := by
  intro fuel
  induction fuel with
  | zero =>intro state h;omega
  | succ fuel ih =>
    intro state hbound
    rw [whileFuel,whileWF]
    cases hs : (step state).val with
    | inl result =>simp only [hs,emit_val]
    | inr next =>
      simp only [hs,emit_val]
      have hn := progress state next hs
      rw [ih next (by omega)]

/-- Value-preserving constant-factor refinement of actual operation traces. -/
structure Refines (factor : ℕ) (actual reference : Comp α) : Prop where
  val_eq : actual.val=reference.val
  cost_le : actual.cost≤factor*reference.cost

theorem Refines.refl (run : Comp α) {factor : ℕ} (hf : 1≤factor) : Refines factor run run := by
  exact ⟨rfl,by nlinarith [Nat.zero_le run.cost]⟩

theorem Refines.bind {factor : ℕ} {actual reference : Comp α}
    (h : Refines factor actual reference) (f g : α→Comp β)
    (hnext : ∀s,Refines factor (f s) (g s)) :
    Refines factor (Comp.bind actual f) (Comp.bind reference g) := by
  constructor
  · simp only [Comp.bind_val',h.val_eq,(hnext reference.val).val_eq]
  · simp only [Comp.bind_cost',h.val_eq]
    have hc := h.cost_le
    have hn := (hnext reference.val).cost_le
    nlinarith

theorem Refines.map {factor : ℕ} {actual reference : Comp α}
    (h : Refines factor actual reference) (f : α→β) :
    Refines factor (Comp.map f actual) (Comp.map f reference) := by
  exact ⟨congrArg f h.val_eq,h.cost_le⟩
end SSSP.Model.Comp
