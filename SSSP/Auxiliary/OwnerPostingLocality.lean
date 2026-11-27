import SSSP.Auxiliary.OwnerPendingLower
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerPostPending_other_localState (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (a : Fin I.A) (hne : ∀ hv : v ≠ auxRoot D cert, a ≠ I.atomOfVertex v hv) :
    (ownerPostPending D cert hmst I v value st).val.localState a = st.localState a := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val',Comp.emit_val]
    cases hslot : st.localState (I.atomOfVertex v hv) with
    | none => rfl
    | some localSt =>
      simp only [Comp.bind_val',Comp.emit_val]
      cases hreg : st.registered (I.atomOfVertex v hv)
      · simp only [hreg,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf (I.atomOfVertex v hv)) with
        | none => exact Function.update_of_ne (hne hv) _ _
        | some fm =>
          simp only [Comp.bind_val',Comp.emitN_val]
          exact Function.update_of_ne (hne hv) _ _
      · exact Function.update_of_ne (hne hv) _ _
  · rfl

theorem ownerPostPending_rep_other_localState (I : OwnerSchedulerIndex D cert hmst)
    (target a : Fin I.A) (hne : a ≠ target) (value : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostPending D cert hmst I (I.rep target) value st).val.localState a = st.localState a := by
  apply ownerPostPending_other_localState
  intro hv
  simpa only [I.rep_atom] using hne

theorem ownerRegisterAtom_selected_localState (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2.localState (I.familyOrder f pos) =
      st.localState (I.familyOrder f pos) := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    { st with registered := Function.update st.registered a true
              deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ) }
  let mid : Comp (OwnerSchedulerState D cert hmst I) :=
    match st1.familySFM f with
    | none => Comp.pure st1
    | some sfm =>
      Comp.bind (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm) fun sfm1 =>
      Comp.bind (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
        splitFindminSFM.split sfm1 ⟨pos.val + 1, h.2⟩ else Comp.pure sfm1) fun sfm2 =>
        Comp.emit .arrayWrite {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  let st2 := mid.val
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
  have hleft : ∀ s, (leftStep s).val.localState a = s.localState a := by
    intro s
    dsimp only [leftStep]
    split_ifs with h
    · apply ownerPostPending_rep_other_localState
      intro heq
      have hp := congrArg Fin.val (I.familyOrder_inj f heq)
      dsimp only at hp
      omega
    · rfl
  have hright : ∀ s, (rightStep s).val.localState a = s.localState a := by
    intro s
    dsimp only [rightStep]
    split_ifs with h
    · apply ownerPostPending_rep_other_localState
      intro heq
      have hp := congrArg Fin.val (I.familyOrder_inj f heq)
      dsimp only at hp
      omega
    · rfl
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    cases hsfm : st.familySFM f <;>
      simp only [ownerRegisterAtom, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
        Comp.realAdd_val, Comp.realMax_val, Comp.pure_val, st1, st2, mid, a, leftStep, rightStep, hsfm] <;>
      split_ifs <;> simp_all only [Comp.bind_val', Comp.emit_val, Comp.realAdd_val, Comp.realMax_val, Comp.pure_val]
  rw [heq]
  rw [hright,hleft]
  dsimp only [st2,mid]
  cases hfm : st1.familySFM f with
  | none => rfl
  | some sfm =>
    simp only [Comp.bind_val',Comp.emit_val]
    rfl



theorem ownerPostPending_deadline (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    : (ownerPostPending D cert hmst I v value st).val.deadline = st.deadline := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val',Comp.emit_val]
    cases hslot : st.localState (I.atomOfVertex v hv) with
    | none => rfl
    | some localSt =>
      simp only [Comp.bind_val',Comp.emit_val]
      cases hreg : st.registered (I.atomOfVertex v hv)
      · simp only [hreg,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf (I.atomOfVertex v hv)) with
        | none => rfl
        | some fm =>
          simp only [Comp.bind_val',Comp.emitN_val]
      · rfl
  · rfl


theorem ownerRegisterAtom_deadline (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2.deadline =
      Function.update st.deadline (I.familyOrder f pos)
        ((z + I.diameter (I.familyOrder f pos) : ℝ) : WithTop ℝ) := by
  simp only [ownerRegisterAtom,Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val]
  cases hs : st.familySFM f <;>
    simp only [hs,Comp.bind_val',Comp.emitN_val,Comp.emit_val,Comp.pure_val]
  all_goals split_ifs <;> simp_all only [Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val,ownerPostPending_deadline]

theorem ownerPostPending_target_localState (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) (value : ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (localSt : OwnerLocalState D cert hmst I (I.atomOfVertex v hv))
    (hslot : st.localState (I.atomOfVertex v hv) = some localSt) :
    (ownerPostPending D cert hmst I v value st).val.localState (I.atomOfVertex v hv) =
      some (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val := by
  unfold ownerPostPending
  simp only [dif_pos hv,Comp.bind_val',Comp.emit_val,hslot]
  cases hreg : st.registered (I.atomOfVertex v hv)
  · simp only [hreg,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
    cases hfm : st.familySFM (I.familyOf (I.atomOfVertex v hv)) with
    | none => exact Function.update_self _ _ _
    | some fm =>
      simp only [Comp.bind_val',Comp.emitN_val,Function.update_self]
  · exact Function.update_self _ _ _

end SSSP.Auxiliary
