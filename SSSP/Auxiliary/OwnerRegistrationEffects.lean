import SSSP.Auxiliary.OwnerExternalPreservation
import SSSP.Auxiliary.OwnerInitialSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerRegisterAtom_stateDecrease (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    OwnerStateDecrease D cert hmst I st (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    { st with registered := Function.update st.registered a true
              deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ) }
  have hr1 : OwnerStateDecrease D cert hmst I st st1 := by
    intro b s hb
    exact ⟨s,hb,rfl,fun _ => le_refl _⟩
  let mid : Comp (OwnerSchedulerState D cert hmst I) :=
    match st1.familySFM f with
    | none => Comp.pure st1
    | some sfm =>
      Comp.bind (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm) fun sfm1 =>
      Comp.bind (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
        splitFindminSFM.split sfm1 ⟨pos.val + 1, h.2⟩ else Comp.pure sfm1) fun sfm2 =>
        Comp.emit .arrayWrite {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  let st2 := mid.val
  have hr2 : OwnerStateDecrease D cert hmst I st st2 := by
    dsimp only [st2,mid]
    cases hfm : st1.familySFM f with
    | none => exact hr1
    | some sfm =>
      simp only [Comp.bind_val', Comp.emit_val]
      exact hr1
  let leftStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if h : lo < pos.val then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val - 1, by omega⟩))
        (max right (z + I.diameter a + I.gap f (pos.val - 1))) s
    else Comp.pure s
  let rightStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val + 1, h.2⟩))
        (max right (z + I.diameter a + I.gap f pos.val)) s
    else Comp.pure s
  have hleft : ∀ s, OwnerStateDecrease D cert hmst I st s → OwnerStateDecrease D cert hmst I st (leftStep s).val := by
    intro s hs
    dsimp only [leftStep]
    split_ifs
    · exact OwnerStateDecrease.trans D cert hmst I hs (ownerPostPending_stateDecrease D cert hmst I _ _ s)
    · exact hs
  have hright : ∀ s, OwnerStateDecrease D cert hmst I st s → OwnerStateDecrease D cert hmst I st (rightStep s).val := by
    intro s hs
    dsimp only [rightStep]
    split_ifs
    · exact OwnerStateDecrease.trans D cert hmst I hs (ownerPostPending_stateDecrease D cert hmst I _ _ s)
    · exact hs
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    cases hsfm : st.familySFM f <;>
      simp only [ownerRegisterAtom, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
        Comp.realAdd_val, Comp.realMax_val, Comp.pure_val, st1, st2, mid, a, leftStep, rightStep, hsfm] <;>
      split_ifs <;> simp_all only [Comp.bind_val', Comp.emit_val, Comp.realAdd_val, Comp.realMax_val, Comp.pure_val]
  rw [heq]
  exact hright _ (hleft st2 hr2)



theorem ownerPostPending_externalRelaxed (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (he : OwnerExternalRelaxed D cert hmst I st) :
    OwnerExternalRelaxed D cert hmst I (ownerPostPending D cert hmst I v value st).val :=
  ownerExternalRelaxed_of_decrease D cert hmst I hr (ownerPostPending_stateDecrease D cert hmst I v value st) he

theorem ownerRegisterAtom_externalRelaxed (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hr : OwnerStorageReady D cert hmst I st)
    (he : OwnerExternalRelaxed D cert hmst I st) :
    OwnerExternalRelaxed D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 :=
  ownerExternalRelaxed_of_decrease D cert hmst I hr (ownerRegisterAtom_stateDecrease D cert hmst I f right z lo hi pos st) he

theorem ownerRegisterAtom_baseOffersPosted (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hb : OwnerBaseOffersPosted D cert hmst I st) :
    OwnerBaseOffersPosted D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 :=
  ownerBaseOffersPosted_advance D cert hmst I
    (ownerStateDecrease_advance D cert hmst I (ownerRegisterAtom_stateDecrease D cert hmst I f right z lo hi pos st)) hb

theorem ownerInitialize_externalRelaxed (I : OwnerSchedulerIndex D cert hmst) :
    OwnerExternalRelaxed D cert hmst I (ownerInitialize D cert hmst I).val := by
  intro a s hs x d hd
  rw [ownerInitialize_emitted_top D cert hmst I a s hs x] at hd
  cases hd

end SSSP.Auxiliary
