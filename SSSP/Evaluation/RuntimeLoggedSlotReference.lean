import SSSP.Evaluation.RuntimeLoggedSlotStep
import SSSP.Model.CompLoopLaws
import SSSP.Evaluation.SlotLoopAccounting
import SSSP.Evaluation.LoggedScanRefinement

/-! Exact comparison of one certified slot step with the bounded reference. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.maxSteps 1500
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

noncomputable def runtimeLoggedSlotZero (X : Fin ONH.K) (expiry : ℝ)
    (current : RuntimeLoggedSlotState ONH hN) : Comp (LoggedState ONH hN) :=
  Comp.emit .arrayWrite ({current.state.1 with status:=Function.update current.state.1.status X (.live current.slotLo expiry current.pieces)},current.state.2)


noncomputable def slotLoggedReferenceStep (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (current : RuntimeLoggedSlotState ONH hN) : Comp (LoggedState ONH hN ⊕ RuntimeLoggedSlotState ONH hN) :=
  match current.pieces with
  | [] => Comp.map Sum.inl (Comp.emit .arrayWrite ({current.state.1 with status := Function.update current.state.1.status X .retired}, current.state.2))
  | _ :: _ =>
    Comp.bind (Comp.realLt current.slotLo v) fun ltV =>
    Comp.bind (KeyEntry.compWithTopLe (current.slotLo : WithTop ℝ) cap) fun leCap =>
    if ltV && leCap then
      Comp.bind (Comp.realAdd current.slotLo (ONH.nu X)) fun b =>
      Comp.bind (Comp.realMax u current.slotLo) fun lower =>
      Comp.bind (Comp.realMin v b) fun upper =>
      Comp.bind (scanZipperLogged aux visitChild X b lower upper cap (4*aux.childLen X+2) [] current.pieces current.state) fun result =>
      Comp.bind (KeyEntry.compWithTopLe (upper : WithTop ℝ) cap) fun alive =>
      match result.1 with
      | [] => Comp.map Sum.inl (Comp.emit .arrayWrite ({result.2.1 with status := Function.update result.2.1.status X .retired}, result.2.2))
      | _ :: _ =>
        if !alive then Comp.map Sum.inl (Comp.emit .arrayWrite ({result.2.1 with status := Function.update result.2.1.status X .retired}, result.2.2))
        else Comp.bind (Comp.realLe b v) fun advance =>
          if advance then Comp.pure (.inr ⟨b,result.1,result.2⟩)
          else Comp.map Sum.inl (Comp.emit .arrayWrite ({result.2.1 with status := Function.update result.2.1.status X (.live current.slotLo expiry result.1)}, result.2.2))
    else Comp.map Sum.inl (Comp.emit .arrayWrite ({current.state.1 with status := Function.update current.state.1.status X (.live current.slotLo expiry current.pieces)}, current.state.2))

private theorem slotLoggedReferenceStep_same (run : Comp (LoggedState ONH hN ⊕ RuntimeLoggedSlotState ONH hN))
    (positive : 1 ≤ run.cost) : Comp.RefinesWith 8 slotStepCredit run run := by
  constructor
  · rfl
  · have hc : slotStepCredit run.val ≤ 5 := by cases run.val <;> simp only [slotStepCredit] <;> omega
    omega

theorem slotLoggedReferenceStep_refines (aux : EvalAux ONH)
    (actual reference : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (hchild : ∀c u v cap parent st, Comp.Refines 8 (actual c u v cap parent st) (reference c u v cap parent st))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (current : RuntimeLoggedSlotState ONH hN) :
    Comp.RefinesWith 8 slotStepCredit (slotLoggedReferenceStep aux actual X u v cap expiry current)
      (slotLoggedReferenceStep aux reference X u v cap expiry current) := by
  cases current with
  | mk lo pieces st =>
    cases pieces with
    | nil => exact slotLoggedReferenceStep_same _ (by change 1 ≤ 1; omega)
    | cons first rest =>
      rw [slotLoggedReferenceStep,slotLoggedReferenceStep]
      apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
      intro ltV
      apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
      intro leCap
      split_ifs with go
      · apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
        intro b
        apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
        intro lower
        apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
        intro upper
        apply Comp.RefinesWith.bind (scanZipperLogged_refines 8 (by decide) aux actual reference hchild X b lower upper cap _ [] (first::rest) st)
        intro result
        apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
        intro alive
        cases result.1 with
        | nil => exact slotLoggedReferenceStep_same _ (by change 1 ≤ 1; omega)
        | cons head tail =>
          split_ifs with retired
          · exact slotLoggedReferenceStep_same _ (by change 1 ≤ 1; omega)
          · apply slotLoggedReferenceStep_same
            simp only [Comp.bind_cost', Comp.realLe, Comp.emit_cost]
            omega
      · exact slotLoggedReferenceStep_same _ (by change 1 ≤ 1; omega)

theorem slotLoggedReferenceStep_erasure (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (current : RuntimeLoggedSlotState ONH hN) :
    Comp.map Comp.CertifiedStep.out (runtimeLoggedSlotStep aux visitChild X u v cap expiry current) =
      slotLoggedReferenceStep aux visitChild X u v cap expiry current := by
  cases current with
  | mk lo pieces st =>
    cases pieces with
    | nil =>rfl
    | cons first rest =>
      rw [runtimeLoggedSlotStep,slotLoggedReferenceStep]
      simp only [Comp.bind_map_loop,Comp.map_bind_loop,Comp.bind_assoc_loop,
        Comp.map_bindCertified_loop,Comp.bindCertified_assoc_loop]
      congr 1
      funext ltV
      congr 1
      funext leCap
      split_ifs with hgo
      · simp only [Comp.bind_map_loop,Comp.map_bind_loop,Comp.bind_assoc_loop,
          Comp.map_bindCertified_loop,Comp.bindCertified_assoc_loop]
        apply Comp.bindCertified_congr_bind
        intro b hb
        congr 1
        funext lower
        apply Comp.bindCertified_congr_bind
        intro upper hu
        congr 1
        funext result
        apply Comp.bindCertified_congr_bind
        intro alive ha
        cases result.1 with
        | nil =>
          simp only [Comp.bind_map_loop,Comp.CertifiedStep.done,Comp.map,Comp.bind,Comp.pure,List.append_nil]
        | cons head tail =>
          split_ifs with hret
          · simp only [Comp.bind_map_loop,Comp.CertifiedStep.done,Comp.map,Comp.bind,Comp.pure,List.append_nil]
          · simp only [Comp.map_bindCertified_loop]
            apply Comp.bindCertified_congr_bind
            intro advance hadvance
            split_ifs with hadvance
            · rfl
            · simp only [Comp.bind_map_loop,Comp.CertifiedStep.done,Comp.map,Comp.bind,Comp.pure,List.append_nil]
      · simp only [Comp.bind_map_loop,Comp.CertifiedStep.done,Comp.map,Comp.bind,Comp.pure,List.append_nil]

theorem runtimeLoggedSlotStep_continue_eq (aux : EvalAux ONH)
    (visitChild : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (fuel : ℕ) (current : RuntimeLoggedSlotState ONH hN) :
    Comp.bind (Comp.map Comp.CertifiedStep.out (runtimeLoggedSlotStep aux visitChild X u v cap expiry current))
      (fun | .inl result =>Comp.pure result
           | .inr next =>visitSlotsLogged aux visitChild X u v cap fuel next.slotLo expiry next.pieces next.state)=
    visitSlotsLogged aux visitChild X u v cap (fuel+1) current.slotLo expiry current.pieces current.state := by
  cases current with
  | mk lo pieces st =>
    cases pieces with
    | nil =>rfl
    | cons first rest =>
      rw [runtimeLoggedSlotStep,visitSlotsLogged]
      simp only [Comp.bind_map_loop,Comp.map_bind_loop,Comp.bind_assoc_loop,
        Comp.map_bindCertified_loop,Comp.bindCertified_assoc_loop]
      congr 1
      funext ltV
      congr 1
      funext leCap
      split_ifs with hgo
      · simp only [Comp.bind_map_loop,Comp.map_bind_loop,Comp.bind_assoc_loop,
          Comp.map_bindCertified_loop,Comp.bindCertified_assoc_loop]
        apply Comp.bindCertified_congr_bind
        intro b hb
        congr 1
        funext lower
        apply Comp.bindCertified_congr_bind
        intro upper hu
        congr 1
        funext result
        apply Comp.bindCertified_congr_bind
        intro alive ha
        cases result.1 with
        | nil =>
          simp only [Comp.bind_map_loop,Comp.CertifiedStep.done,Comp.map,Comp.bind,Comp.pure,List.append_nil]
        | cons head tail =>
          split_ifs with hret
          · simp only [Comp.bind_map_loop,Comp.CertifiedStep.done,Comp.map,Comp.bind,Comp.pure,List.append_nil]
          · simp only [Comp.bindCertified_assoc_loop]
            apply Comp.bindCertified_congr_bind
            intro advance hadvance
            split_ifs with hadvance
            · rfl
            · simp only [Comp.bind_map_loop,Comp.CertifiedStep.done,Comp.map,Comp.bind,Comp.pure,List.append_nil]
      · simp only [Comp.bind_map_loop,Comp.CertifiedStep.done,Comp.map,Comp.bind,Comp.pure,List.append_nil]

theorem runtimeLoggedSlotFuel_eq_reference (aux : EvalAux ONH)
    (visitChild : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ) :
    ∀fuel current,
    slotBareLoop (fun s =>Comp.map Comp.CertifiedStep.out (runtimeLoggedSlotStep aux visitChild X u v cap expiry s))
      (runtimeLoggedSlotZero X expiry) fuel current=
      visitSlotsLogged aux visitChild X u v cap fuel current.slotLo expiry current.pieces current.state := by
  intro fuel
  induction fuel with
  | zero =>intro current;rfl
  | succ fuel ih =>
    intro current
    rw [slotBareLoop]
    calc
      _=Comp.bind (Comp.map Comp.CertifiedStep.out (runtimeLoggedSlotStep aux visitChild X u v cap expiry current))
        (fun | .inl result =>Comp.pure result
             | .inr next =>visitSlotsLogged aux visitChild X u v cap fuel next.slotLo expiry next.pieces next.state) := by
          congr 1
          funext result
          cases result with
          | inl done =>rfl
          | inr next =>exact ih next
      _=_ := runtimeLoggedSlotStep_continue_eq aux visitChild X u v cap expiry fuel current

theorem runtimeLoggedSlotFuel_refines (aux : EvalAux ONH)
    (actual reference : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (hchild : ∀c u v cap parent st,Comp.Refines 8 (actual c u v cap parent st) (reference c u v cap parent st))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (fuel : ℕ) (current : RuntimeLoggedSlotState ONH hN) :
    Comp.RefinesWith 8 (fun _ => 3)
      (Comp.whileFuel (fun s =>Comp.map Comp.CertifiedStep.out (runtimeLoggedSlotStep aux actual X u v cap expiry s))
        (runtimeLoggedSlotZero X expiry) fuel current)
      (visitSlotsLogged aux reference X u v cap fuel current.slotLo expiry current.pieces current.state) := by
  have erased : (fun s => Comp.map Comp.CertifiedStep.out (runtimeLoggedSlotStep aux reference X u v cap expiry s)) =
      slotLoggedReferenceStep aux reference X u v cap expiry := by
    funext s
    exact slotLoggedReferenceStep_erasure aux reference X u v cap expiry s
  have h := slotControlled_refines
    (fun s =>Comp.map Comp.CertifiedStep.out (runtimeLoggedSlotStep aux actual X u v cap expiry s))
    (slotLoggedReferenceStep aux reference X u v cap expiry)
    (runtimeLoggedSlotZero X expiry) (runtimeLoggedSlotZero X expiry)
    (fun s => by
      rw [slotLoggedReferenceStep_erasure]
      exact slotLoggedReferenceStep_refines aux actual reference hchild X u v cap expiry s)
    (fun s => ⟨rfl,by change 1+3≤8*1;omega⟩) fuel current
  have href := runtimeLoggedSlotFuel_eq_reference aux reference X u v cap expiry fuel current
  rw [erased] at href
  rw [href] at h
  exact h

end SSSP.Evaluation
