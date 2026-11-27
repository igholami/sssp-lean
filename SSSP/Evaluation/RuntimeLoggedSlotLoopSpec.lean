import SSSP.Evaluation.RuntimeLoggedSlotLoop
import SSSP.Evaluation.RuntimeLoggedSlotReference
import SSSP.Evaluation.LoggedSlotCostRefinement

/-! The well-founded slot loop executes exactly the sufficiently long bounded
traversal used in the paper's amortized proof. Floor expressions occur here only
as proof bounds, never in the runtime loop. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

theorem visitSlotsLoggedUnbounded_refines (aux : EvalAux ONH)
    (actual reference : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (hchild : ∀c u v cap parent st,Comp.Refines 8 (actual c u v cap parent st) (reference c u v cap parent st))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (hnu : 0<ONH.nu X) (hcap : cap≤(expiry : WithTop ℝ))
    (lo : ℝ) (pieces : List (EvalPiece ONH.K)) (st : LoggedState ONH hN)
    (hle : lo≤min v expiry) :
    Comp.RefinesWith 8 (fun _ => 3)
      (visitSlotsLoggedUnbounded aux actual X u v cap expiry hnu hcap lo pieces st)
      (visitSlotsLogged aux reference X u v cap (slotsFuel lo (min v expiry) (ONH.nu X)) lo expiry pieces st) := by
  unfold visitSlotsLoggedUnbounded Comp.runCertifiedWhile
  have he := Comp.whileFuel_eq_whileWF
    (fun s =>Comp.map Comp.CertifiedStep.out (runtimeLoggedSlotStep aux actual X u v cap expiry s))
    (runtimeLoggedSlotZero X expiry) (fun s =>slotsLeft s.slotLo (min v expiry) (ONH.nu X))
    (fun s t ht =>runtimeLoggedSlotAdvance_decreases X v expiry cap hnu hcap s t
      ((runtimeLoggedSlotStep aux actual X u v cap expiry s).val.progress t ht))
    (slotsFuel lo (min v expiry) (ONH.nu X)) ⟨lo,pieces,st⟩ (slotsFuel_ge hle)
  rw [← he]
  exact runtimeLoggedSlotFuel_refines aux actual reference hchild X u v cap expiry _ _

theorem visitSlotsLoggedRuntime_spec (aux : EvalAux ONH)
    (actual reference : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (hchild : ∀c u v cap parent st,Comp.Refines 8 (actual c u v cap parent st) (reference c u v cap parent st))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (hcap : cap≤(expiry : WithTop ℝ))
    (lo : ℝ) (pieces : List (EvalPiece ONH.K)) (st : LoggedState ONH hN) :
    let run :=visitSlotsLoggedRuntime aux actual X u v cap expiry hcap lo pieces st
    let spec :=visitSlotsLogged aux reference X u v cap (slotsFuel lo (min v expiry) (ONH.nu X)) lo expiry pieces st
    Comp.Refines 8 run spec := by
  dsimp only
  by_cases hv : v<lo
  · have ht : (Comp.realLt v lo).val=true := decide_eq_true hv
    have hf : slotsFuel lo (min v expiry) (ONH.nu X)=0 := by
      exact if_pos (lt_of_le_of_lt (min_le_left _ _) hv)
    constructor <;> simp only [visitSlotsLoggedRuntime,Comp.bind_val',Comp.bind_cost',ht,↓reduceIte,dite_true,dite_false,hf,visitSlotsLogged]
    change 1+1≤8*1;omega
  · have ht : (Comp.realLt v lo).val=false := decide_eq_false hv
    by_cases he : expiry<lo
    · have het : (Comp.realLt expiry lo).val=true := decide_eq_true he
      have hf : slotsFuel lo (min v expiry) (ONH.nu X)=0 := by
        exact if_pos (lt_of_le_of_lt (min_le_right _ _) he)
      constructor <;> simp only [visitSlotsLoggedRuntime,Comp.bind_val',Comp.bind_cost',ht,het,Bool.false_eq_true,↓reduceIte,dite_true,dite_false,hf,visitSlotsLogged]
      change 1+(1+1)≤8*1;omega
    · have het : (Comp.realLt expiry lo).val=false := decide_eq_false he
      have hle : lo≤min v expiry := le_min (le_of_not_gt hv) (le_of_not_gt he)
      by_cases hp : 0<ONH.nu X
      · have hpt : (Comp.realLt 0 (ONH.nu X)).val=true := decide_eq_true hp
        have hr := visitSlotsLoggedUnbounded_refines aux actual reference hchild X u v cap expiry hp hcap lo pieces st hle
        constructor
        · simpa only [visitSlotsLoggedRuntime,Comp.bind_val',Comp.bindCertified_val,
            ht,het,hpt,Bool.false_eq_true,↓reduceIte,dite_true,dite_false] using hr.val_eq
        · have hc := hr.cost_le
          simp only [visitSlotsLoggedRuntime,Comp.bind_val',Comp.bind_cost',Comp.bindCertified_val,Comp.bindCertified_cost,
            Comp.realLt_cost,Comp.emit_cost,ht,het,hpt,Bool.false_eq_true,↓reduceIte,dite_true,dite_false,
            Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
          omega
      · have hpt : (Comp.realLt 0 (ONH.nu X)).val=false := decide_eq_false hp
        have hratio : (min v expiry-lo)/(ONH.nu X)≤0 :=
          div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (le_of_not_gt hp)
        have hf : slotsFuel lo (min v expiry) (ONH.nu X)=2 := by
          simp only [slotsFuel,not_lt.mpr hle,↓reduceIte,dite_true,dite_false,Nat.floor_eq_zero.mpr (by linarith : (min v expiry-lo)/(ONH.nu X)<1)]
        have hr := visitSlotsLogged_refines_with aux actual reference hchild X u v cap 2 lo expiry pieces st
        constructor
        · simpa only [visitSlotsLoggedRuntime,Comp.bind_val',Comp.bindCertified_val,
            ht,het,hpt,Bool.false_eq_true,↓reduceIte,dite_true,dite_false,hf] using hr.val_eq
        · have hc := hr.cost_le
          simp only [visitSlotsLoggedRuntime,Comp.bind_val',Comp.bind_cost',Comp.bindCertified_val,Comp.bindCertified_cost,
            Comp.realLt_cost,Comp.emit_cost,ht,het,hpt,Bool.false_eq_true,↓reduceIte,dite_true,dite_false,hf,
            Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
          omega

end SSSP.Evaluation
