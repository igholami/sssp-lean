import SSSP.Auxiliary.OwnerReadyPosting
import SSSP.Auxiliary.OwnerRegistrationReady
import SSSP.Auxiliary.OwnerRegistrationSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
 theorem ownerRegisterAtom_readyFor (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ) (f : Fin I.F) (right z : ℝ) (lo hi : ℕ)
    (pos : Fin (I.familySize f)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerRegistrationInv D cert hmst I clock st)
    (hready : OwnerReadyFor D cert hmst I eligible clock st)
    (hclock : ∀ a, I.familyOf a = f → clock a ≤ right)
    (hunreg : st.registered (I.familyOrder f pos) = false)
    (hkey : st.familyKeys f pos = (z : WithTop ℝ)) (htime : clock (I.familyOrder f pos) ≤ z)
    (x : Fin (I.bundle (I.familyOrder f pos)).cap.D.N)
    (hz : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle (I.familyOrder f pos)).cap.D.proj x) ≤ (z : WithTop ℝ)) :
    OwnerReadyFor D cert hmst I eligible clock
      (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with registered := Function.update st.registered a true
             deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ)}
  have hr1 : OwnerReadyFor D cert hmst I (fun b => eligible b ∧ b ≠ a) clock st1 := by
    intro b hb t ht
    have hcap : st1.deadline b = st.deadline b := Function.update_of_ne hb.2 _ _
    rw [hcap]
    exact hready b hb.1 t ht
  have h1 : OwnerRegistrationInv D cert hmst I clock st1 :=  ownerRegistrationInv_mark D cert hmst I clock st h a (z + I.diameter a)
  obtain ⟨sfm,hsfm⟩ := h.storage.family_present f
  let sfm1 := (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm).val
  let sfm2 := (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
    splitFindminSFM.split sfm1 ⟨pos.val + 1,h.2⟩ else Comp.pure sfm1).val
  let st2 : OwnerSchedulerState D cert hmst I :=
    {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  have hr2 : OwnerReadyFor D cert hmst I (fun b => eligible b ∧ b ≠ a) clock st2 := hr1
  have h2 := ownerRegistrationInv_sfm_update D cert hmst I clock st1 h1 f sfm2
  let leftStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if h : lo < pos.val then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val - 1,by omega⟩))
        (max right (z + I.diameter a + I.gap f (pos.val - 1))) s
    else Comp.pure s
  let rightStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val + 1,h.2⟩))
        (max right (z + I.diameter a + I.gap f pos.val)) s
    else Comp.pure s
  have hleft : ∀ s, OwnerRegistrationInv D cert hmst I clock s ∧ OwnerReadyFor D cert hmst I (fun b => eligible b ∧ b ≠ a) clock s →
      OwnerRegistrationInv D cert hmst I clock (leftStep s).val ∧ OwnerReadyFor D cert hmst I (fun b => eligible b ∧ b ≠ a) clock (leftStep s).val := by
    intro s hs
    dsimp only [leftStep]
    split_ifs with hp
    · have hf := ownerBoundary_left_offer_feasible D cert hmst I f pos (by omega) x z right hz
      have ht : ∀ hv : I.rep (I.familyOrder f ⟨pos.val - 1, by omega⟩) ≠ auxRoot D cert, clock (I.atomOfVertex (I.rep (I.familyOrder f ⟨pos.val - 1, by omega⟩)) hv) ≤ max right (z + I.diameter a + I.gap f (pos.val - 1)) := by
        intro hv
        rw [I.rep_atom]
        exact (hclock _ (I.familyOf_order _ _)).trans (le_max_left _ _)
      exact ⟨ownerRegistrationInv_post D cert hmst I clock s hs.1 _ _ hf ht,
        ownerPostPending_readyFor D cert hmst I _ clock _ _ s hs.1.storage hs.2 hf ht⟩
    · exact hs
  have hright : ∀ s, OwnerRegistrationInv D cert hmst I clock s ∧ OwnerReadyFor D cert hmst I (fun b => eligible b ∧ b ≠ a) clock s →
      OwnerRegistrationInv D cert hmst I clock (rightStep s).val ∧ OwnerReadyFor D cert hmst I (fun b => eligible b ∧ b ≠ a) clock (rightStep s).val := by
    intro s hs
    dsimp only [rightStep]
    split_ifs with hp
    · have hf := ownerBoundary_right_offer_feasible D cert hmst I f pos hp.2 x z right hz
      have ht : ∀ hv : I.rep (I.familyOrder f ⟨pos.val + 1, hp.2⟩) ≠ auxRoot D cert, clock (I.atomOfVertex (I.rep (I.familyOrder f ⟨pos.val + 1, hp.2⟩)) hv) ≤ max right (z + I.diameter a + I.gap f pos.val) := by
        intro hv
        rw [I.rep_atom]
        exact (hclock _ (I.familyOf_order _ _)).trans (le_max_left _ _)
      exact ⟨ownerRegistrationInv_post D cert hmst I clock s hs.1 _ _ hf ht,
        ownerPostPending_readyFor D cert hmst I _ clock _ _ s hs.1.storage hs.2 hf ht⟩
    · exact hs
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    simp only [ownerRegisterAtom,Comp.bind_val',Comp.emitN_val,Comp.emit_val,Comp.realAdd_val,
      Comp.realMax_val,Comp.pure_val,st1,st2,sfm1,sfm2,a,leftStep,rightStep,hsfm]
    split_ifs <;> simp_all only [Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,Comp.pure_val]
  have hrest := (hright _ (hleft st2 ⟨h2,hr2⟩)).2
  rw [← heq] at hrest
  obtain ⟨selected,hselected,hselectedReady⟩ := ownerRegisterAtom_first_ready D cert hmst I f right z (clock a)
    lo hi pos st h.storage h.lower h.unopened h.structural h.localFeasible hunreg hkey htime
  intro b hb t ht
  by_cases hba : b = a
  · subst b
    have heq : t = selected := Option.some.inj (ht.symm.trans hselected)
    subst t
    exact hselectedReady
  · exact hrest b ⟨hb,hba⟩ t ht
end SSSP.Auxiliary
