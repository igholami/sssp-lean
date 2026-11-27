import SSSP.Model.CertifiedBind
import SSSP.Model.CertifiedStep
import SSSP.Evaluation.SlotPotential
import SSSP.Evaluation.LoggedEvaluator

/-! One executed slot iteration. Only actual primitive results determine
continuation; the progress certificate is erased. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

structure RuntimeLoggedSlotState (ONH : OrderedNormalizedHierarchy D) (hN : 1≤D.N) where
  slotLo : ℝ
  pieces : List (EvalPiece ONH.K)
  state : LoggedState ONH hN

def runtimeLoggedSlotAdvance (X : Fin ONH.K) (v : ℝ) (cap : WithTop ℝ)
    (next current : RuntimeLoggedSlotState ONH hN) : Prop :=
  next.slotLo=current.slotLo+ONH.nu X ∧next.slotLo≤v ∧(next.slotLo : WithTop ℝ)≤cap

noncomputable def runtimeLoggedSlotStep (aux : EvalAux ONH)
    (visitChild : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (current : RuntimeLoggedSlotState ONH hN) :
    Comp (Comp.CertifiedStep (β := LoggedState ONH hN) (runtimeLoggedSlotAdvance X v cap) current) :=
  match current.pieces with
  | [] =>Comp.map Comp.CertifiedStep.done
      (Comp.emit .arrayWrite ({current.state.1 with status:=Function.update current.state.1.status X .retired},current.state.2))
  | _::_ =>
    Comp.bind (Comp.realLt current.slotLo v) fun ltV =>
    Comp.bind (KeyEntry.compWithTopLe (current.slotLo : WithTop ℝ) cap) fun leCap =>
    if ltV &&leCap then
      Comp.bindCertified (Comp.realAdd current.slotLo (ONH.nu X)) fun b hb =>
      Comp.bind (Comp.realMax u current.slotLo) fun lower =>
      Comp.bindCertified (Comp.realMin v b) fun upper hupper =>
      Comp.bind (scanZipperLogged aux visitChild X b lower upper cap (4*aux.childLen X+2) [] current.pieces current.state)
        fun result =>
      Comp.bindCertified (KeyEntry.compWithTopLe (upper : WithTop ℝ) cap) fun alive halive =>
      match result.1 with
      | [] =>Comp.map Comp.CertifiedStep.done
          (Comp.emit .arrayWrite ({result.2.1 with status:=Function.update result.2.1.status X .retired},result.2.2))
      | _::_ =>
        if hret : (!alive)=true then
          Comp.map Comp.CertifiedStep.done
            (Comp.emit .arrayWrite ({result.2.1 with status:=Function.update result.2.1.status X .retired},result.2.2))
        else
          Comp.bindCertified (Comp.realLe b v) fun advance hadvance =>
          if hgo : advance=true then by
            have hbefore : b≤v := of_decide_eq_true (hadvance.symm.trans hgo)
            have hlive : alive=true := by
              cases alive with
              | false =>exact False.elim (hret rfl)
              | true =>rfl
            have hcap : (upper : WithTop ℝ)≤cap :=
              (KeyEntry.compWithTopLe_val _ _).mp (halive.symm.trans hlive)
            have hu : upper=b := hupper.trans ((Comp.realMin_val v b).trans (min_eq_right hbefore))
            have hb' : b=current.slotLo+ONH.nu X := hb.trans (Comp.realAdd_val _ _)
            exact Comp.pure (Comp.CertifiedStep.next
              ({slotLo:=b,pieces:=result.1,state:=result.2} : RuntimeLoggedSlotState ONH hN)
              ⟨hb',hbefore,by simpa only [hu] using hcap⟩)
          else
            Comp.map Comp.CertifiedStep.done
              (Comp.emit .arrayWrite ({result.2.1 with status:=Function.update result.2.1.status X (.live current.slotLo expiry result.1)},result.2.2))
    else Comp.map Comp.CertifiedStep.done
      (Comp.emit .arrayWrite ({current.state.1 with status:=Function.update current.state.1.status X (.live current.slotLo expiry current.pieces)},current.state.2))

theorem runtimeLoggedSlotAdvance_decreases (X : Fin ONH.K) (v expiry : ℝ) (cap : WithTop ℝ)
    (hnu : 0<ONH.nu X) (hcap : cap≤(expiry : WithTop ℝ))
    (current next : RuntimeLoggedSlotState ONH hN) (hnext : runtimeLoggedSlotAdvance X v cap next current) :
    slotsLeft next.slotLo (min v expiry) (ONH.nu X)<slotsLeft current.slotLo (min v expiry) (ONH.nu X) := by
  have he := hnext.1
  have hlen := hnext.2.1
  have hbound := hnext.2.2
  have hext : next.slotLo≤expiry := WithTop.coe_le_coe.mp (hbound.trans hcap)
  have hlo : current.slotLo≤min v expiry := le_min (by linarith) (by linarith)
  have hm := slotsLeft_step hnu hlo
  rw [←he] at hm
  omega

noncomputable def visitSlotsLoggedUnbounded (aux : EvalAux ONH)
    (visitChild : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (hnu : 0<ONH.nu X) (hcap : cap≤(expiry : WithTop ℝ))
    (slotLo : ℝ) (pieces : List (EvalPiece ONH.K)) (st : LoggedState ONH hN) : Comp (LoggedState ONH hN) :=
  Comp.runCertifiedWhile (runtimeLoggedSlotAdvance X v cap) (runtimeLoggedSlotStep aux visitChild X u v cap expiry)
    (fun s =>slotsLeft s.slotLo (min v expiry) (ONH.nu X))
    (fun s t ht =>runtimeLoggedSlotAdvance_decreases X v expiry cap hnu hcap s t ht)
    ⟨slotLo,pieces,st⟩
end SSSP.Evaluation
