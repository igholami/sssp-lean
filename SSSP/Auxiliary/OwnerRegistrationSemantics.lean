import SSSP.Auxiliary.OwnerFamilyKeyClean
import SSSP.Auxiliary.OwnerWitnessAvailability
import SSSP.Auxiliary.OwnerChronologicalFrontier
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Constructed clocks in the activated family never exceed this cell's right
endpoint, including atoms visited earlier at the same marker. -/
theorem ownerClockProvenance_family_right (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (clock : Fin I.A → ℝ) (hp : OwnerClockProvenance D cert hmst I m clock)
    (cell : OwnerFamilyActivation I.F) (hm : cell ∈ I.activations m) :
    ∀ a, I.familyOf a = cell.family → clock a ≤ cell.right := by
  intro a ha
  obtain ⟨k,hk,hleft,hright,hh,hmk⟩ := (hc.activation_iff m cell).mp hm
  rcases hp a with hz | ⟨previous,prev,hprev,hfamily,hclock,horder⟩
  · rw [hz,hright,hleft]
    have hw := (I.width_pos cell.family).le
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) hw
  · obtain ⟨j,hj,hpl,hpr,hph,hpj⟩ := (hc.activation_iff previous prev).mp hprev
    have hf : prev.family = cell.family := hfamily.trans ha
    rw [hf] at hpj
    have hjk : j ≤ k := by
      by_contra hnot
      have hlt := ownerFamilyMarker_order D cert hmst I cell.family k j m previous hmk hpj (by omega)
      omega
    have hcast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hmul := mul_le_mul_of_nonneg_right hcast (I.width_pos cell.family).le
    rw [hclock,hpr,hpl,hf,hright,hleft]
    linarith

structure OwnerRegistrationInv (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I) : Prop where
  storage : OwnerStorageReady D cert hmst I st
  structural : OwnerLocalStructural D cert hmst I st
  unopened : OwnerUnregisteredUnopened D cert hmst I st
  lower : OwnerPendingLower D cert hmst I st
  keys : OwnerFamilyKeysFeasible D cert hmst I st
  keyClean : OwnerFamilyKeyClean D cert hmst I clock st
  clean : OwnerCleanFrontiers D cert hmst I clock st
  feasible : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st
  localFeasible : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st

theorem ownerRegistrationInv_post (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerRegistrationInv D cert hmst I clock st) (v : Fin (auxGraph D cert).n) (d : ℝ)
    (hf : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v ≤ (d : WithTop ℝ))
    (ht : ∀ hv : v ≠ auxRoot D cert, clock (I.atomOfVertex v hv) ≤ d) :
    OwnerRegistrationInv D cert hmst I clock (ownerPostPending D cert hmst I v d st).val :=
  ⟨ownerPostPending_storageReady D cert hmst I v d st h.storage,
   ownerPostPending_localStructural D cert hmst I v d st h.structural,
   ownerPostPending_unregisteredUnopened D cert hmst I v d st h.unopened,
   ownerPostPending_pendingLower D cert hmst I v d st h.storage h.lower h.unopened h.structural,
   ownerPostPending_familyKeysFeasible D cert hmst I v d st h.keys h.structural h.feasible hf,
   ownerPostPending_familyKeyClean D cert hmst I clock v d st h.storage h.keyClean h.unopened h.structural h.clean ht,
   ownerPostPending_cleanFrontiers D cert hmst I clock v d st h.clean h.structural ht,
   ownerPostPending_labelsFeasible D cert hmst I [(auxRoot D cert,0)] v d st h.feasible hf,
   ownerPostPending_localFeasible D cert hmst I [(auxRoot D cert,0)] v d st h.localFeasible h.structural hf⟩

theorem ownerRegistrationInv_mark (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerRegistrationInv D cert hmst I clock st) (a : Fin I.A) (expiry : ℝ) :
    OwnerRegistrationInv D cert hmst I clock
      {st with registered := Function.update st.registered a true
               deadline := Function.update st.deadline a (expiry : WithTop ℝ)} := by
  refine ⟨⟨h.storage.local_present,h.storage.family_present⟩,h.structural,?_,?_,h.keys,?_,h.clean,h.feasible,h.localFeasible⟩
  · intro b hb s hs X
    have hba : b ≠ a := by intro he; subst b; simpa using hb
    exact h.unopened b (by simpa only [Function.update_of_ne hba] using hb) s hs X
  · intro b hb s hs x
    have hba : b ≠ a := by intro he; subst b; simpa using hb
    exact h.lower b (by simpa only [Function.update_of_ne hba] using hb) s hs x
  · intro b hb
    have hba : b ≠ a := by intro he; subst b; simpa using hb
    exact h.keyClean b (by simpa only [Function.update_of_ne hba] using hb)

theorem ownerRegistrationInv_sfm_update (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerRegistrationInv D cert hmst I clock st) (f : Fin I.F)
    (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f)) :
    OwnerRegistrationInv D cert hmst I clock
      {st with familySFM := Function.update st.familySFM f (some sfm)} :=
  ⟨ownerStorageReady_family_update D cert hmst I st h.storage f sfm,h.structural,h.unopened,
    h.lower,h.keys,h.keyClean,h.clean,h.feasible,h.localFeasible⟩

/-- Actual registration preserves all local and pending temporal invariants;
the two padded offers respect the family's current right frontier. -/
theorem ownerRegisterAtom_registrationInv (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (f : Fin I.F) (right z : ℝ) (lo hi : ℕ)
    (pos : Fin (I.familySize f)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerRegistrationInv D cert hmst I clock st)
    (hclock : ∀ a, I.familyOf a = f → clock a ≤ right)
    (x : Fin (I.bundle (I.familyOrder f pos)).cap.D.N)
    (hz : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle (I.familyOrder f pos)).cap.D.proj x) ≤ (z : WithTop ℝ)) :
    OwnerRegistrationInv D cert hmst I clock
      (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with registered := Function.update st.registered a true
             deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ)}
  have h1 := ownerRegistrationInv_mark D cert hmst I clock st h a (z + I.diameter a)
  obtain ⟨sfm,hsfm⟩ := h.storage.family_present f
  let sfm1 := (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm).val
  let sfm2 := (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
    splitFindminSFM.split sfm1 ⟨pos.val + 1,h.2⟩ else Comp.pure sfm1).val
  let st2 : OwnerSchedulerState D cert hmst I :=
    {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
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
  have hleft : ∀ s, OwnerRegistrationInv D cert hmst I clock s →
      OwnerRegistrationInv D cert hmst I clock (leftStep s).val := by
    intro s hs
    dsimp only [leftStep]
    split_ifs with hp
    · apply ownerRegistrationInv_post D cert hmst I clock s hs
      · exact ownerBoundary_left_offer_feasible D cert hmst I f pos (by omega) x z right hz
      · intro hv
        rw [I.rep_atom]
        exact (hclock _ (I.familyOf_order _ _)).trans (le_max_left _ _)
    · exact hs
  have hright : ∀ s, OwnerRegistrationInv D cert hmst I clock s →
      OwnerRegistrationInv D cert hmst I clock (rightStep s).val := by
    intro s hs
    dsimp only [rightStep]
    split_ifs with hp
    · apply ownerRegistrationInv_post D cert hmst I clock s hs
      · exact ownerBoundary_right_offer_feasible D cert hmst I f pos hp.2 x z right hz
      · intro hv
        rw [I.rep_atom]
        exact (hclock _ (I.familyOf_order _ _)).trans (le_max_left _ _)
    · exact hs
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    simp only [ownerRegisterAtom,Comp.bind_val',Comp.emitN_val,Comp.emit_val,Comp.realAdd_val,
      Comp.realMax_val,Comp.pure_val,st1,st2,sfm1,sfm2,a,leftStep,rightStep,hsfm]
    split_ifs <;> simp_all only [Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,Comp.pure_val]
  rw [heq]
  exact hright _ (hleft st2 h2)
end SSSP.Auxiliary
