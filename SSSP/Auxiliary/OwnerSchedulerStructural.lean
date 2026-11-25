import SSSP.Auxiliary.OwnerSchedulerInvariants
import SSSP.Evaluation.SlotPotential
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Concrete mutable local states carry the evaluator's structural and ghost
invariants; the witnesses are proof-only and are never used as runtime labels. -/
def OwnerLocalStructural (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a localSt, st.localState a = some localSt →
    ∃ cuts ghost, StructInv (I.bundle a).onh cuts localSt (fun _ => False) ∧
      GhostInv (I.bundle a).onh localSt ghost (fun _ => False)

theorem ownerLocalStructural_local_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerLocalStructural D cert hmst I st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hf : ∃ cuts ghost, StructInv (I.bundle a).onh cuts localSt (fun _ => False) ∧
      GhostInv (I.bundle a).onh localSt ghost (fun _ => False)) :
    OwnerLocalStructural D cert hmst I
      {st with localState := Function.update st.localState a (some localSt)} := by
  intro a' s hs
  by_cases ha : a' = a
  · subst a'
    simp only [Function.update_self] at hs
    cases hs
    exact hf
  · simp only [Function.update_of_ne ha] at hs
    exact h a' s hs

theorem ownerPostPending_localStructural (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalStructural D cert hmst I st)
 :
    OwnerLocalStructural D cert hmst I (ownerPostPending D cert hmst I v value st).val := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => exact hf
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      obtain ⟨cuts, ghost, hstruct, hghost⟩ := hf a localSt hs
      have hlocal : ∃ cuts ghost, StructInv (I.bundle a).onh cuts localSt' (fun _ => False) ∧
          GhostInv (I.bundle a).onh localSt' ghost (fun _ => False) :=
        ⟨cuts, ghost, (decreaseLeaf_spec hstruct _ _).1,
          (decreaseLeaf_ghost_pot hstruct hghost _ _).1⟩
      have hnew := ownerLocalStructural_local_update D cert hmst I st hf a localSt' hlocal
      cases hg : st.registered a
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf a) with
        | none => exact hnew
        | some fm =>
          simp only [Comp.bind_val', Comp.emitN_val]
          exact hnew
      · exact hnew
  · exact hf


theorem ownerInitializeLocals_localStructural (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalStructural D cert hmst I (ownerInitializeLocals D cert hmst I as st).val := by
  induction as generalizing st with
  | nil => exact hf
  | cons a rest ih =>
    obtain ⟨cuts, hstruct, _, _, hstatus, _⟩ :=
      initEvalState_spec (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)
    let ghost : GhostState (I.bundle a).onh :=
      { clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0 }
    have hg : GhostInv (I.bundle a).onh
        (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val ghost (fun _ => False) := by
      constructor
      · intro u w hu hpar
        rfl
      · intro X lo ex pieces hnot hs
        rw [hstatus] at hs
        cases hs
    exact ih _ (ownerLocalStructural_local_update D cert hmst I st hf a _ ⟨cuts, ghost, hstruct, hg⟩)

theorem ownerPostOfferList_localStructural (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalStructural D cert hmst I (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact hf
  | cons offer rest ih => exact ih _ (ownerPostPending_localStructural D cert hmst I _ _ st hf)

theorem ownerProcessEmissionLog_localStructural (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalStructural D cert hmst I (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact hf
  | cons event rest ih => exact ih _ (ownerPostOfferList_localStructural D cert hmst I _ st hf)

theorem ownerRegisterAtom_localStructural (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hready : OwnerStorageReady D cert hmst I st)
    (hf : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalStructural D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    { st with registered := Function.update st.registered a true
              deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ) }
  have hr1 : OwnerLocalStructural D cert hmst I st1 := hf
  obtain ⟨sfm, hsfm⟩ := hready.family_present f
  let sfm1 := (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm).val
  let sfm2 := (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
    splitFindminSFM.split sfm1 ⟨pos.val + 1, h.2⟩ else Comp.pure sfm1).val
  let st2 : OwnerSchedulerState D cert hmst I :=
    {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  have hr2 : OwnerLocalStructural D cert hmst I st2 :=
    hr1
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
  have hleft : ∀ s, OwnerLocalStructural D cert hmst I s → OwnerLocalStructural D cert hmst I (leftStep s).val := by
    intro s hs
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_localStructural D cert hmst I _ _ s hs
    · exact hs
  have hright : ∀ s, OwnerLocalStructural D cert hmst I s → OwnerLocalStructural D cert hmst I (rightStep s).val := by
    intro s hs
    dsimp only [rightStep]
    split_ifs
    · exact ownerPostPending_localStructural D cert hmst I _ _ s hs
    · exact hs
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    simp only [ownerRegisterAtom, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
      Comp.realAdd_val, Comp.realMax_val, Comp.pure_val, st1, st2, sfm1, sfm2, a, leftStep, rightStep, hsfm]
    split_ifs <;> simp_all only [Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.pure_val]
  rw [heq]
  exact hright _ (hleft st2 hr2)


theorem ownerInitializeFamilies_localStructural (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalStructural D cert hmst I (ownerInitializeFamilies D cert hmst I fs st).val := by
  intro a localSt hs
  rw [(ownerInitializeFamilies_slots D cert hmst I fs st).2.2] at hs
  exact hf a localSt hs

theorem ownerSeedUpperBounds_localStructural (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalStructural D cert hmst I (ownerSeedUpperBounds D cert hmst I vs st).val := by
  induction vs generalizing st with
  | nil => exact hf
  | cons v rest ih => exact ih _ (ownerPostPending_localStructural D cert hmst I _ _ st hf)

theorem ownerSeedRootEdges_localStructural (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalStructural D cert hmst I (ownerSeedRootEdges D cert hmst I es st).val := by
  induction es generalizing st with
  | nil => exact hf
  | cons e rest ih => exact ih _ (ownerPostPending_localStructural D cert hmst I _ _ st hf)

/-- Actual allocation, native upper bounds and direct root edges establish all
local evaluator representation invariants before the activation interpreter. -/
theorem ownerInitialize_localStructural (I : OwnerSchedulerIndex D cert hmst) :
    OwnerLocalStructural D cert hmst I (ownerInitialize D cert hmst I).val := by
  have hempty : OwnerLocalStructural D cert hmst I (ownerEmptyState D cert hmst I) := by
    intro a localSt h
    cases h
  exact ownerSeedRootEdges_localStructural D cert hmst I _ _
    (ownerSeedUpperBounds_localStructural D cert hmst I _ _
      (ownerInitializeFamilies_localStructural D cert hmst I _ _
        (ownerInitializeLocals_localStructural D cert hmst I _ _ hempty)))

end SSSP.Auxiliary
