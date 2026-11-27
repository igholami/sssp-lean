import SSSP.Model.CertifiedBind
import SSSP.Model.While

set_option autoImplicit false
namespace SSSP.Model.Comp
variable {α β : Type}

theorem Refines.mono {factor larger : ℕ} {actual reference : Comp α}
    (h : Refines factor actual reference) (hle : factor≤larger) : Refines larger actual reference :=
  ⟨h.val_eq,h.cost_le.trans (Nat.mul_le_mul_right reference.cost hle)⟩

theorem Refines.bindCertified (factor : ℕ) (hf : 1≤factor) (run : Comp α)
    (actual : (a : α)→a=run.val→Comp β) (reference : α→Comp β)
    (hnext : ∀a ha,Refines factor (actual a ha) (reference a)) :
    Refines factor (bindCertified run actual) (Comp.bind run reference) := by
  have hn := hnext run.val rfl
  constructor
  · exact hn.val_eq
  · simp only [bindCertified_cost,Comp.bind_cost']
    have hp : run.cost≤factor*run.cost := (Refines.refl run hf).cost_le
    have hc := hn.cost_le
    nlinarith only [hp,hc]
end SSSP.Model.Comp
