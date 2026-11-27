import SSSP.Model.While

/-! Erased progress certificates for executed loop steps. -/
set_option autoImplicit false
namespace SSSP.Model.Comp
variable {α β : Type}

structure CertifiedStep (relation : α→α→ Prop) (current : α) where
  out : β⊕α
  progress : ∀next,out=.inr next → relation next current

namespace CertifiedStep
variable {relation : α→α→ Prop} {current : α}
def done (value : β) : CertifiedStep (β := β) relation current :=
  ⟨.inl value,by intro next h;cases h⟩
def next (value : α) (hprogress : relation value current) : CertifiedStep (β := β) relation current :=
  ⟨.inr value,fun _ h =>(Sum.inr.inj h) ▸hprogress⟩
end CertifiedStep

noncomputable def runCertifiedWhile (relation : α→α→ Prop)
    (step : ∀s,Comp (CertifiedStep (β := β) relation s)) (measure : α→ℕ)
    (progress : ∀s t,relation t s → measure t<measure s) (initial : α) : Comp β :=
  whileWF (fun s =>Comp.map CertifiedStep.out (step s)) measure
    (fun s t ht =>progress s t ((step s).val.progress t ht)) initial
end SSSP.Model.Comp
