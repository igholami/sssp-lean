import SSSP.Auxiliary.OwnerStateAdvance
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerExitsPosted_advance (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (h : OwnerStateAdvance D cert hmst I st st')
    {u : Fin (auxGraph D cert).n} {d : ℝ} (hp : OwnerExitsPosted D cert hmst I st u d) :
    OwnerExitsPosted D cert hmst I st' u d := by
  intro e he v value hc
  exact ownerOfferPosted_advance D cert hmst I h (hp e he v value hc)

theorem ownerExternalRelaxed_of_decrease (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (hr : OwnerStorageReady D cert hmst I st)
    (h : OwnerStateDecrease D cert hmst I st st') (he : OwnerExternalRelaxed D cert hmst I st) :
    OwnerExternalRelaxed D cert hmst I st' := by
  intro a finalSt hfinal x d hd
  obtain ⟨old,hold⟩ := hr.local_present a
  obtain ⟨after,hafter,hEm,hTent⟩ := h a old hold
  have hsame : after = finalSt := Option.some.inj (hafter.symm.trans hfinal)
  subst after
  have holdemit : old.emitted x = (d : WithTop ℝ) := by rwa [hEm] at hd
  exact ownerExitsPosted_mono D cert hmst I h (he a old hold x d holdemit)

/-- Actual local execution closes the external-relaxation invariant: old emitted
sources retain posted offers, and every newly emitted source appears in the
incremental log whose retained exits are all consumed before returning. -/
theorem ownerVisitAtomCell_externalRelaxed (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (hw : hi = lo + I.width (I.familyOf a))
    (st : OwnerSchedulerState D cert hmst I) (hr : OwnerStorageReady D cert hmst I st)
    (he : OwnerExternalRelaxed D cert hmst I st)
    (localSt : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some localSt)
    (hready : OwnerCellReady D cert hmst I a lo (st.deadline a) localSt) :
    OwnerExternalRelaxed D cert hmst I (ownerVisitAtomCell D cert hmst I a lo hi st).val := by
  obtain ⟨cuts,ghost,hs,hg,hf,hclean,hclip,hlive⟩ := hready
  let res := (visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (st.deadline a) none (localSt,[])).val
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some res.1)}
  let final := (ownerProcessEmissionLog D cert hmst I a res.2 st1).val
  have hr1 : OwnerStorageReady D cert hmst I st1 := ownerStorageReady_local_update D cert hmst I st hr a res.1
  have hdec : OwnerStateDecrease D cert hmst I st1 final :=
    ownerProcessEmissionLog_stateDecrease D cert hmst I a res.2 st1
  have hactual : (ownerVisitAtomCell D cert hmst I a lo hi st).val = final := by
    simp only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hslot]
    rfl
  have hadv : OwnerStateAdvance D cert hmst I st final := by
    rw [← hactual]
    exact ownerVisitAtomCell_stateAdvance D cert hmst I a lo hi hw st localSt hslot
      ⟨cuts,ghost,hs,hg,hf,hclean,hclip,hlive⟩
  have htrace := visitNodeLogged_traceInv (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (st.deadline a) none localSt [] (structInv_emissionTraceInv_nil hs)
  have hcoverage := visitNodeLogged_new_emissions_logged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (st.deadline a) none localSt
  rw [hactual]
  intro b finalSt hfinal x d hd
  obtain ⟨old,hold⟩ := hr.local_present b
  obtain ⟨after,hafter,hEm,hTent⟩ := hadv b old hold
  have hsame : after = finalSt := Option.some.inj (hafter.symm.trans hfinal)
  subst after
  cases holdemit : old.emitted x with
  | coe oldValue =>
    have hvals : oldValue = d := WithTop.coe_injective ((hEm x oldValue holdemit).symm.trans hd)
    subst oldValue
    exact ownerExitsPosted_advance D cert hmst I hadv (he b old hold x d holdemit)
  | top =>
    by_cases hb : b = a
    · subst b
      have holdsame : old = localSt := Option.some.inj (hold.symm.trans hslot)
      subst old
      obtain ⟨after,hafter,hEm',hTent'⟩ := hdec a res.1 (Function.update_self _ _ _)
      have hsame : after = finalSt := Option.some.inj (hafter.symm.trans hfinal)
      subst after
      have hnew : res.1.emitted x = (d : WithTop ℝ) := by rwa [hEm'] at hd
      have hnot : res.1.emitted x ≠ ⊤ := by rw [hnew]; exact WithTop.coe_ne_top
      obtain ⟨value,hlog⟩ := hcoverage x holdemit hnot
      have hconsistent := htrace.consistent x value hlog
      have hvals : value = d := WithTop.coe_injective (hconsistent.symm.trans hnew)
      subst value
      exact ownerProcessEmissionLog_posted D cert hmst I a res.2 st1 hr1 x d hlog
    · have hold1 : st1.localState b = some old := (Function.update_of_ne hb _ _).trans hold
      obtain ⟨after,hafter,hEm',hTent'⟩ := hdec b old hold1
      have hsame : after = finalSt := Option.some.inj (hafter.symm.trans hfinal)
      subst after
      have hbad : (⊤ : WithTop ℝ) = (d : WithTop ℝ) := by simpa only [hEm',holdemit] using hd
      cases hbad

end SSSP.Auxiliary
