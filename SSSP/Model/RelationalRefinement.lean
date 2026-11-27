import SSSP.Model.While

/-! Proof-only comparison of differently represented outputs. `denote` appears
only in propositions: no runtime map executes a signed-register decoding. -/
set_option autoImplicit false
namespace SSSP.Model.Comp
variable {α β γ δ : Type}

structure RefinesVia (denote : α→β) (factor : ℕ)
    (actual : Comp α) (reference : Comp β) : Prop where
  val_eq : denote actual.val=reference.val
  cost_le : actual.cost≤factor*reference.cost

theorem RefinesVia.bind {denote : α→β} {resultDenote : γ→δ} {factor : ℕ}
    {actual : Comp α} {reference : Comp β} (first : RefinesVia denote factor actual reference)
    (next : α→Comp γ) (referenceNext : β→Comp δ)
    (rest : ∀state,RefinesVia resultDenote factor (next state) (referenceNext (denote state))) :
    RefinesVia resultDenote factor (Comp.bind actual next) (Comp.bind reference referenceNext) :=by
  constructor
  · simp only [bind_val']
    rw [(rest actual.val).val_eq,first.val_eq]
  · simp only [bind_cost']
    have hf:=first.cost_le
    have hs:=(rest actual.val).cost_le
    rw [first.val_eq] at hs
    nlinarith

theorem RefinesVia.correct {denote : α→β} {factor : ℕ}
    {actual : Comp α} {reference : Comp β} (refinement : RefinesVia denote factor actual reference)
    (P : β→Prop) (correct : P reference.val) : P (denote actual.val) :=by
  rw [refinement.val_eq]
  exact correct
end SSSP.Model.Comp
