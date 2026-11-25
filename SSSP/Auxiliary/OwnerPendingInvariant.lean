import SSSP.Auxiliary.OwnerSchedulerStructural
import SSSP.Auxiliary.OwnerSchedulerFeasibility
import SSSP.Evaluation.TemporalPosting
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- An atom remains completely unopened until its family registration event. -/
def OwnerUnregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a, st.registered a = false → ∀ localSt, st.localState a = some localSt →
    ∀ X, localSt.status X = .unopened

theorem ownerPending_local_update_unopened (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerUnregisteredUnopened D cert hmst I st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hs : ∀ X, st.registered a = false → localSt.status X = .unopened) :
    OwnerUnregisteredUnopened D cert hmst I
      {st with localState := Function.update st.localState a (some localSt)} := by
  intro b hb s heq X
  by_cases hba : b = a
  · subst b
    simp only [Function.update_self] at heq
    cases heq
    exact hs X hb
  · simp only [Function.update_of_ne hba] at heq
    exact hf b hb s heq X

theorem ownerPostPending_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerUnregisteredUnopened D cert hmst I (ownerPostPending D cert hmst I v value st).val := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hslot : st.localState (I.atomOfVertex v hv) with
    | none => exact hf
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      let st1 : OwnerSchedulerState D cert hmst I :=
        {st with localState := Function.update st.localState a (some localSt')}
      have hnew : OwnerUnregisteredUnopened D cert hmst I st1 :=
        ownerPending_local_update_unopened D cert hmst I st hf a localSt' (by
          intro X hreg
          rw [decreaseLeaf_status_eq]
          exact hf a hreg localSt hslot X)
      cases hg : st.registered a
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf a) with
        | none => exact hnew
        | some fm =>
          simp only [Comp.bind_val', Comp.emitN_val]
          exact hnew
      · exact hnew
  · exact hf

theorem ownerPostOfferList_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerUnregisteredUnopened D cert hmst I (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact hf
  | cons offer rest ih => exact ih _ (ownerPostPending_unregisteredUnopened D cert hmst I _ _ st hf)

theorem ownerProcessEmissionLog_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerUnregisteredUnopened D cert hmst I (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact hf
  | cons event rest ih => exact ih _ (ownerPostOfferList_unregisteredUnopened D cert hmst I _ st hf)

theorem ownerVisitAtomCell_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerUnregisteredUnopened D cert hmst I st) (hreg : st.registered a = true) :
    OwnerUnregisteredUnopened D cert hmst I (ownerVisitAtomCell D cert hmst I a lo hi st).val := by
  simp only [ownerVisitAtomCell, Comp.bind_val', Comp.emit_val]
  cases hslot : st.localState a with
  | none => exact hf
  | some localSt =>
    simp only [Comp.bind_val', Comp.emit_val]
    apply ownerProcessEmissionLog_unregisteredUnopened D cert hmst I
    apply ownerPending_local_update_unopened D cert hmst I st hf a
    intro X hfalse
    rw [hreg] at hfalse
    cases hfalse

/-- The selected local root covers the entire actual leaf sequence. -/
theorem ownerIndex_root_interval (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    (I.bundle a).onh.leafLo (I.localRoot a) = 0 ∧
    (I.bundle a).onh.leafHi (I.localRoot a) = (I.bundle a).cap.D.N := by
  let p0 : Fin (I.bundle a).cap.D.N := ⟨0, by have := I.localN_pos a; omega⟩
  let pLast : Fin (I.bundle a).cap.D.N :=
    ⟨(I.bundle a).cap.D.N - 1, by have := I.localN_pos a; omega⟩
  have h0 := ((I.bundle a).onh.leafInterval_mem (I.localRoot a) ((I.bundle a).onh.posLeaf p0)).mp
    (I.localRoot_all a _)
  have hlast := ((I.bundle a).onh.leafInterval_mem (I.localRoot a) ((I.bundle a).onh.posLeaf pLast)).mp
    (I.localRoot_all a _)
  rw [(I.bundle a).onh.leafPos_posLeaf] at h0 hlast
  have hb := (I.bundle a).onh.leafInterval_bounds (I.localRoot a)
  dsimp only [p0,pLast] at h0 hlast
  omega

/-- While the atom is unopened, its real root minimum bounds every pending
local label, so a due family key provides the clean clipping frontier. -/
theorem ownerLocal_minimum_le_all (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (st : OwnerLocalState D cert hmst I a) (cuts : Finset ℕ)
    (hs : StructInv (I.bundle a).onh cuts st (fun _ => False))
    (hu : st.status (I.localRoot a) = .unopened) :
    ∀ x, (splitFindminSFM.findMin st.sfm
      (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩ : Fin (I.bundle a).cap.D.N)).val.key ≤ st.tent x := by
  have hex := hs.root_unopened_exact _ (I.localRoot_mem a) hu
  obtain ⟨hlo,hhi⟩ := ownerIndex_root_interval D cert hmst I a
  rw [hlo,hhi] at hex
  let p : Fin (I.bundle a).cap.D.N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩
  have hfm := (splitFindminSFM.findMin_spec st.sfm
    (fun p => st.tent ((I.bundle a).onh.posLeaf p)) cuts p hs.vc hs.sfm_valid).1
  rw [hfm, specFindMin_of_exactInterval hex p rfl]
  intro x
  have h := (rangeMin_key_spec (fun p => st.tent ((I.bundle a).onh.posLeaf p)) hex.1 hex.2.1).1
    ((I.bundle a).onh.leafPos x) (Nat.zero_le _) ((I.bundle a).onh.leafPos x).isLt
  simpa only [(I.bundle a).onh.posLeaf_leafPos] using h

/-- Proof-only current clipping frontiers for the persistent local evaluators. -/
def OwnerCleanFrontiers (I : OwnerSchedulerIndex D cert hmst) (time : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a localSt, st.localState a = some localSt → CleanBefore localSt (I.localRoot a) (time a)

theorem ownerCleanFrontiers_local_update (I : OwnerSchedulerIndex D cert hmst)
    (time : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerCleanFrontiers D cert hmst I time st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hc : CleanBefore localSt (I.localRoot a) (time a)) :
    OwnerCleanFrontiers D cert hmst I time
      {st with localState := Function.update st.localState a (some localSt)} := by
  intro b s hs
  by_cases hb : b = a
  · subst b
    simp only [Function.update_self] at hs
    cases hs
    exact hc
  · simp only [Function.update_of_ne hb] at hs
    exact hf b s hs

/-- A real native pending decrease preserves all current clipping frontiers when
its timestamp is nonretroactive at the receiving atom. -/
theorem ownerPostPending_cleanFrontiers (I : OwnerSchedulerIndex D cert hmst)
    (time : Fin I.A → ℝ) (v : Fin (auxGraph D cert).n) (value : ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (hc : OwnerCleanFrontiers D cert hmst I time st)
    (hs : OwnerLocalStructural D cert hmst I st)
    (htime : ∀ hv : v ≠ auxRoot D cert, time (I.atomOfVertex v hv) ≤ value) :
    OwnerCleanFrontiers D cert hmst I time (ownerPostPending D cert hmst I v value st).val := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hslot : st.localState (I.atomOfVertex v hv) with
    | none => exact hc
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      let st1 : OwnerSchedulerState D cert hmst I :=
        {st with localState := Function.update st.localState a (some localSt')}
      obtain ⟨cuts,ghost,hstruct,hghost⟩ := hs a localSt hslot
      have hnew : OwnerCleanFrontiers D cert hmst I time st1 :=
        ownerCleanFrontiers_local_update D cert hmst I time st hc a localSt'
          (decreaseLeaf_cleanBefore hstruct (I.localRoot a) (time a) (hc a localSt hslot)
            (I.native v hv) value (htime hv))
      cases hreg : st.registered a
      · simp only [hreg, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf a) with
        | none => exact hnew
        | some fm =>
          simp only [Comp.bind_val', Comp.emitN_val]
          exact hnew
      · exact hnew
  · exact hc

theorem ownerRegisterAtom_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerUnregisteredUnopened D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    { st with registered := Function.update st.registered a true
              deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ) }
  have hr1 : OwnerUnregisteredUnopened D cert hmst I st1 := by
    intro b hb localSt hslot X
    by_cases hba : b = a
    · subst b
      change Function.update st.registered a true a = false at hb
      simp only [Function.update_self] at hb
      cases hb
    · have hold : st.registered b = false := by
        change Function.update st.registered a true b = false at hb
        simpa only [Function.update_of_ne hba] using hb
      exact hf b hold localSt hslot X
  let mid : Comp (OwnerSchedulerState D cert hmst I) :=
    match st1.familySFM f with
    | none => Comp.pure st1
    | some sfm =>
      Comp.bind (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm) fun sfm1 =>
      Comp.bind (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
        splitFindminSFM.split sfm1 ⟨pos.val + 1, h.2⟩ else Comp.pure sfm1) fun sfm2 =>
        Comp.emit .arrayWrite {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  let st2 := mid.val
  have hr2 : OwnerUnregisteredUnopened D cert hmst I st2 := by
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
  have hleft : ∀ s, OwnerUnregisteredUnopened D cert hmst I s → OwnerUnregisteredUnopened D cert hmst I (leftStep s).val := by
    intro s hs
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_unregisteredUnopened D cert hmst I _ _ s hs
    · exact hs
  have hright : ∀ s, OwnerUnregisteredUnopened D cert hmst I s → OwnerUnregisteredUnopened D cert hmst I (rightStep s).val := by
    intro s hs
    dsimp only [rightStep]
    split_ifs
    · exact ownerPostPending_unregisteredUnopened D cert hmst I _ _ s hs
    · exact hs
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    cases hsfm : st.familySFM f <;>
      simp only [ownerRegisterAtom, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
        Comp.realAdd_val, Comp.realMax_val, Comp.pure_val, st1, st2, mid, a, leftStep, rightStep, hsfm] <;>
      split_ifs <;> simp_all only [Comp.bind_val', Comp.emit_val, Comp.realAdd_val, Comp.realMax_val, Comp.pure_val]
  rw [heq]
  exact hright _ (hleft st2 hr2)


theorem ownerInitializeLocals_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerUnregisteredUnopened D cert hmst I (ownerInitializeLocals D cert hmst I as st).val := by
  induction as generalizing st with
  | nil => exact hf
  | cons a rest ih =>
    have hstatus := (initEvalState_spec (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤))
    obtain ⟨cuts,hs,ht,he,hst,hc⟩ := hstatus
    exact ih _ (ownerPending_local_update_unopened D cert hmst I st hf a _ (fun X _ => congrFun hst X))

theorem ownerInitializeFamilies_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerUnregisteredUnopened D cert hmst I (ownerInitializeFamilies D cert hmst I fs st).val := by
  induction fs generalizing st with
  | nil => exact hf
  | cons f rest ih => exact ih _ hf

theorem ownerSeedUpperBounds_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerUnregisteredUnopened D cert hmst I (ownerSeedUpperBounds D cert hmst I vs st).val := by
  induction vs generalizing st with
  | nil => exact hf
  | cons v rest ih => exact ih _ (ownerPostPending_unregisteredUnopened D cert hmst I _ _ st hf)

theorem ownerSeedRootEdges_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerUnregisteredUnopened D cert hmst I (ownerSeedRootEdges D cert hmst I es st).val := by
  induction es generalizing st with
  | nil => exact hf
  | cons e rest ih => exact ih _ (ownerPostPending_unregisteredUnopened D cert hmst I _ _ st hf)

theorem ownerInitialize_unregisteredUnopened (I : OwnerSchedulerIndex D cert hmst) :
    OwnerUnregisteredUnopened D cert hmst I (ownerInitialize D cert hmst I).val := by
  have hempty : OwnerUnregisteredUnopened D cert hmst I (ownerEmptyState D cert hmst I) := by
    intro a ha localSt h; cases h
  exact ownerSeedRootEdges_unregisteredUnopened D cert hmst I _ _
    (ownerSeedUpperBounds_unregisteredUnopened D cert hmst I _ _
      (ownerInitializeFamilies_unregisteredUnopened D cert hmst I _ _
        (ownerInitializeLocals_unregisteredUnopened D cert hmst I _ _ hempty)))

end SSSP.Auxiliary
