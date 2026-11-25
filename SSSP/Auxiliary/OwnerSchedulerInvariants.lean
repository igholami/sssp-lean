import SSSP.Auxiliary.OwnerSchedulerCore

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Every indexed atom and family has its allocated persistent sequence state. -/
structure OwnerStorageReady (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop where
  local_present : ∀ a, ∃ localSt, st.localState a = some localSt
  family_present : ∀ f, ∃ sfm, st.familySFM f = some sfm

theorem ownerStorageReady_local_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerStorageReady D cert hmst I st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a) :
    OwnerStorageReady D cert hmst I
      {st with localState := Function.update st.localState a (some localSt)} := by
  refine ⟨?_, h.family_present⟩
  intro a'
  by_cases heq : a' = a
  · subst a'; exact ⟨localSt, Function.update_self _ _ _⟩
  · obtain ⟨old, hold⟩ := h.local_present a'
    exact ⟨old, (Function.update_of_ne heq _ _).trans hold⟩

theorem ownerStorageReady_family_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerStorageReady D cert hmst I st)
    (f : Fin I.F) (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f)) :
    OwnerStorageReady D cert hmst I
      {st with familySFM := Function.update st.familySFM f (some sfm)} := by
  refine ⟨h.local_present, ?_⟩
  intro f'
  by_cases heq : f' = f
  · subst f'; exact ⟨sfm, Function.update_self _ _ _⟩
  · obtain ⟨old, hold⟩ := h.family_present f'
    exact ⟨old, (Function.update_of_ne heq _ _).trans hold⟩

theorem ownerPostPending_root (I : OwnerSchedulerIndex D cert hmst) (d : ℝ)
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostPending D cert hmst I (auxRoot D cert) d st).val = st := by
  simp only [ownerPostPending, ne_eq, not_true_eq_false, ↓reduceDIte, Comp.pure_val]

/-- The output source label is assigned by a charged zero and array write,
independently of the contents of the emitted-copy minimum array. -/
theorem ownerDistancesWithIndex_root (I : OwnerSchedulerIndex D cert hmst) :
    (ownerDistancesWithIndex D cert hmst I).val (auxRoot D cert) = (0 : WithTop ℝ) := by
  simp only [ownerDistancesWithIndex, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
    Function.update_self, WithTop.coe_zero]

/-- The traced local initialization fills precisely its requested atom slots. -/
theorem ownerInitializeLocals_slots (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I) :
    (∀ a ∈ as, ∃ localSt, (ownerInitializeLocals D cert hmst I as st).val.localState a = some localSt) ∧
    (∀ a, a ∉ as → (ownerInitializeLocals D cert hmst I as st).val.localState a = st.localState a) ∧
    (ownerInitializeLocals D cert hmst I as st).val.familySFM = st.familySFM := by
  induction as generalizing st with
  | nil =>
    refine ⟨?_, fun _ _ => rfl, rfl⟩
    intro a ha; cases ha
  | cons a rest ih =>
    simp only [ownerInitializeLocals, Comp.bind_val', Comp.emit_val]
    let localSt := (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val
    let st1 : OwnerSchedulerState D cert hmst I :=
      {st with localState := Function.update st.localState a (some localSt)}
    have hr := ih st1
    refine ⟨?_, ?_, hr.2.2⟩
    · intro a' ha'
      by_cases hm : a' ∈ rest
      · exact hr.1 a' hm
      · have heq : a' = a := (List.mem_cons.mp ha').resolve_right hm
        subst a'
        refine ⟨localSt, ?_⟩
        rw [hr.2.1 a hm]
        exact Function.update_self _ _ _
    · intro a' hnot
      have hne : a' ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hm : a' ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
      exact (hr.2.1 a' hm).trans (Function.update_of_ne hne _ _)

/-- The traced family initialization fills all requested family SFM slots and
preserves every already allocated local state. -/
theorem ownerInitializeFamilies_slots (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I) :
    (∀ f ∈ fs, ∃ sfm, (ownerInitializeFamilies D cert hmst I fs st).val.familySFM f = some sfm) ∧
    (∀ f, f ∉ fs → (ownerInitializeFamilies D cert hmst I fs st).val.familySFM f = st.familySFM f) ∧
    (ownerInitializeFamilies D cert hmst I fs st).val.localState = st.localState := by
  induction fs generalizing st with
  | nil =>
    refine ⟨?_, fun _ _ => rfl, rfl⟩
    intro f hf; cases hf
  | cons f rest ih =>
    simp only [ownerInitializeFamilies, Comp.bind_val', Comp.emitN_val]
    let sfm := (splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)).val
    let st1 : OwnerSchedulerState D cert hmst I :=
      { st with
        familySFM := Function.update st.familySFM f (some sfm)
        pieces := Function.update st.pieces f [.unreg 0 (I.familySize f - 1)] }
    have hr := ih st1
    refine ⟨?_, ?_, hr.2.2⟩
    · intro f' hf'
      by_cases hm : f' ∈ rest
      · exact hr.1 f' hm
      · have heq : f' = f := (List.mem_cons.mp hf').resolve_right hm
        subst f'
        refine ⟨sfm, ?_⟩
        rw [hr.2.1 f hm]
        exact Function.update_self _ _ _
    · intro f' hnot
      have hne : f' ≠ f := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hm : f' ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
      exact (hr.2.1 f' hm).trans (Function.update_of_ne hne _ _)

/-- Pending-key updates never deallocate an atom or family sequence. -/
theorem ownerPostPending_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hready : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerPostPending D cert hmst I v value st).val := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => exact hready
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      let st1 : OwnerSchedulerState D cert hmst I :=
        {st with localState := Function.update st.localState a (some localSt')}
      have hr := ownerStorageReady_local_update D cert hmst I st hready a localSt'
      cases hg : st.registered a
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf a) with
        | none => exact hr
        | some fm =>
          simp only [Comp.bind_val', Comp.emitN_val]
          let fm' := (splitFindminSFM.decrease fm (I.familyPos a)
            (splitFindminSFM.findMin localSt'.sfm
              (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩ : Fin (I.bundle a).cap.D.N)).val.key).val
          have hr2 := ownerStorageReady_family_update D cert hmst I st1 hr (I.familyOf a) fm'
          exact ⟨hr2.local_present, hr2.family_present⟩
      · simpa only [hg, ↓reduceIte, Comp.pure_val] using hr
  · exact hready

theorem ownerPostOfferList_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (hready : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact hready
  | cons p rest ih =>
    simp only [ownerPostOfferList, Comp.bind_val']
    exact ih _ (ownerPostPending_storageReady D cert hmst I p.1 p.2 st hready)

theorem ownerProcessEmissionLog_storageReady (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I)
    (hready : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact hready
  | cons p rest ih =>
    simp only [ownerProcessEmissionLog, Comp.bind_val']
    exact ih _ (ownerPostOfferList_storageReady D cert hmst I _ st hready)

theorem ownerVisitAtomCell_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hready : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerVisitAtomCell D cert hmst I a lo hi st).val := by
  simp only [ownerVisitAtomCell, Comp.bind_val', Comp.emit_val]
  cases hs : st.localState a with
  | none => exact hready
  | some localSt =>
    simp only [Comp.bind_val', Comp.emit_val]
    exact ownerProcessEmissionLog_storageReady D cert hmst I a _ _
      (ownerStorageReady_local_update D cert hmst I st hready a _)

/-- Registration and its two padded boundary offers retain all allocated
state slots, including both family SFM splits. -/
theorem ownerRegisterAtom_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hready : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    { st with registered := Function.update st.registered a true
              deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ) }
  have hr1 : OwnerStorageReady D cert hmst I st1 := ⟨hready.local_present, hready.family_present⟩
  obtain ⟨sfm, hsfm⟩ := hready.family_present f
  let sfm1 := (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm).val
  let sfm2 := (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
    splitFindminSFM.split sfm1 ⟨pos.val + 1, h.2⟩ else Comp.pure sfm1).val
  let st2 : OwnerSchedulerState D cert hmst I :=
    {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  have hr2 : OwnerStorageReady D cert hmst I st2 :=
    ownerStorageReady_family_update D cert hmst I st1 hr1 f sfm2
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
  have hleft : ∀ s, OwnerStorageReady D cert hmst I s → OwnerStorageReady D cert hmst I (leftStep s).val := by
    intro s hs
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_storageReady D cert hmst I _ _ s hs
    · exact hs
  have hright : ∀ s, OwnerStorageReady D cert hmst I s → OwnerStorageReady D cert hmst I (rightStep s).val := by
    intro s hs
    dsimp only [rightStep]
    split_ifs
    · exact ownerPostPending_storageReady D cert hmst I _ _ s hs
    · exact hs
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    simp only [ownerRegisterAtom, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
      Comp.realAdd_val, Comp.realMax_val, Comp.pure_val, st1, st2, sfm1, sfm2, a, leftStep, rightStep, hsfm]
    split_ifs <;> simp_all only [Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.pure_val]
  rw [heq]
  exact hright _ (hleft st2 hr2)

/-- Every actual family cursor step preserves the allocated local and SFM slots. -/
theorem ownerScanFamily_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (doneRev todo : List (EvalPiece (I.familySize f)))
    (st : OwnerSchedulerState D cert hmst I) (hr : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I
      (ownerScanFamily D cert hmst I f left right fuel doneRev todo st).val.2 := by
  induction fuel generalizing doneRev todo st with
  | zero => exact hr
  | succ fuel ih =>
    cases todo with
    | nil => exact hr
    | cons p rest =>
      cases p with
      | unreg lo hi =>
        simp only [ownerScanFamily]
        split
        · split
          · exact ih _ _ st hr
          · simp only [Comp.bind_val']
            split
            · exact ih _ _ st hr
            · split
              · exact ih _ _ _ (ownerRegisterAtom_storageReady D cert hmst I _ _ _ _ _ _ st hr)
              · exact ih _ _ st hr
        · exact ih _ _ st hr
      | reg pos =>
        simp only [ownerScanFamily, Comp.bind_val']
        repeat' first
        | exact ih _ _ _ (ownerVisitAtomCell_storageReady D cert hmst I _ _ _ st hr)
        | split

theorem ownerRunActivation_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerRunActivation D cert hmst I cell st).val := by
  have h := ownerScanFamily_storageReady D cert hmst I cell.family cell.left cell.right
    (4 * I.familySize cell.family + 2) [] (st.pieces cell.family) st hr
  exact ⟨h.local_present, h.family_present⟩

theorem ownerRunActivationList_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (cells : List (OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerRunActivationList D cert hmst I cells st).val := by
  induction cells generalizing st with
  | nil => exact hr
  | cons cell rest ih =>
    exact ih _ (ownerRunActivation_storageReady D cert hmst I cell st hr)

theorem ownerRunMarkers_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (markers : List (Fin I.M)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerRunMarkers D cert hmst I markers st).val := by
  induction markers generalizing st with
  | nil => exact hr
  | cons marker rest ih =>
    exact ih _ (ownerRunActivationList_storageReady D cert hmst I _ st hr)

theorem ownerSeedUpperBounds_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerSeedUpperBounds D cert hmst I vs st).val := by
  induction vs generalizing st with
  | nil => exact hr
  | cons v rest ih =>
    exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr)

theorem ownerSeedRootEdges_storageReady (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    OwnerStorageReady D cert hmst I (ownerSeedRootEdges D cert hmst I es st).val := by
  induction es generalizing st with
  | nil => exact hr
  | cons e rest ih =>
    exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr)

/-- The concrete initializer allocates every heterogeneous local evaluator and
family sequence before any activation can run. -/
theorem ownerInitialize_storageReady (I : OwnerSchedulerIndex D cert hmst) :
    OwnerStorageReady D cert hmst I (ownerInitialize D cert hmst I).val := by
  let st1 := (ownerInitializeLocals D cert hmst I (List.finRange I.A)
    (ownerEmptyState D cert hmst I)).val
  let st2 := (ownerInitializeFamilies D cert hmst I (List.finRange I.F) st1).val
  have hl := ownerInitializeLocals_slots D cert hmst I (List.finRange I.A)
    (ownerEmptyState D cert hmst I)
  have hf := ownerInitializeFamilies_slots D cert hmst I (List.finRange I.F) st1
  have hr : OwnerStorageReady D cert hmst I st2 := by
    constructor
    · intro a
      change ∃ localSt, st2.localState a = some localSt
      dsimp only [st2]
      rw [hf.2.2]
      exact hl.1 a (List.mem_finRange a)
    · intro f
      exact hf.1 f (List.mem_finRange f)
  exact ownerSeedRootEdges_storageReady D cert hmst I _ _
    (ownerSeedUpperBounds_storageReady D cert hmst I _ st2 hr)

/-- Allocation persists through the complete actual marker schedule. -/
theorem ownerSchedule_storageReady (I : OwnerSchedulerIndex D cert hmst) :
    OwnerStorageReady D cert hmst I
      (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val :=
  ownerRunMarkers_storageReady D cert hmst I _ _ (ownerInitialize_storageReady D cert hmst I)

end SSSP.Auxiliary
