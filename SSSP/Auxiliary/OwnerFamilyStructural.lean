import SSSP.Auxiliary.OwnerSchedulerCore
import SSSP.Auxiliary.OwnerFamilyPieces
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

structure OwnerFamilySFMInv (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ f : Fin I.F, Finset ℕ) : Prop where
  vc : ∀ f, ValidCuts (I.familySize f) (cuts f)
  valid : ∀ f sfm, st.familySFM f = some sfm →
    splitFindminSFM.Valid sfm (st.familyKeys f) (cuts f)

def OwnerFamilyStructural (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∃ cuts, OwnerFamilySFMInv D cert hmst I st cuts ∧
    ∀ f, FamilyPiecesValid (cuts f) (st.pieces f)

 theorem ownerFamilySFMInv_decrease (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ f : Fin I.F, Finset ℕ)
    (h : OwnerFamilySFMInv D cert hmst I st cuts) (f : Fin I.F)
    (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hslot : st.familySFM f = some sfm) (i : Fin (I.familySize f)) (v : WithTop ℝ) :
    OwnerFamilySFMInv D cert hmst I
      {st with
        familySFM := Function.update st.familySFM f (some (splitFindminSFM.decrease sfm i v).val)
        familyKeys := Function.update st.familyKeys f
          (Function.update (st.familyKeys f) i (min (st.familyKeys f i) v))} cuts := by
  refine ⟨h.vc,?_⟩
  intro g sfm' hs
  by_cases hg : g = f
  · subst g
    simp only [Function.update_self] at hs ⊢
    cases Option.some.inj hs
    exact splitFindminSFM.decrease_valid sfm _ _ i v (h.vc f) (h.valid f sfm hslot)
  · simpa only [Function.update_of_ne hg] using h.valid g sfm' (by simpa only [Function.update_of_ne hg] using hs)

 theorem ownerPostPending_familySFMInv (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (cuts : ∀ f : Fin I.F, Finset ℕ) (h : OwnerFamilySFMInv D cert hmst I st cuts) :
    OwnerFamilySFMInv D cert hmst I (ownerPostPending D cert hmst I v value st).val cuts := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => exact h
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      let st1 : OwnerSchedulerState D cert hmst I :=
        {st with localState := Function.update st.localState a (some localSt')}
      have h1 : OwnerFamilySFMInv D cert hmst I st1 cuts := ⟨h.vc,h.valid⟩
      cases hr : st.registered a
      · simp only [hr, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hf : st.familySFM (I.familyOf a) with
        | none => exact h1
        | some sfm =>
          simp only [Comp.bind_val', Comp.emitN_val, KeyEntry.compWithTopMin_val]
          exact ownerFamilySFMInv_decrease D cert hmst I st1 cuts h1 _ sfm hf _ _
      · exact h1
  · exact h

 theorem ownerPostPending_pieces (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostPending D cert hmst I v value st).val.pieces = st.pieces := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => rfl
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      cases hr : st.registered (I.atomOfVertex v hv)
      · simp only [hr, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hf : st.familySFM (I.familyOf (I.atomOfVertex v hv)) <;> rfl
      · rfl
  · rfl

 theorem ownerPostPending_registered (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostPending D cert hmst I v value st).val.registered = st.registered := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => rfl
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      cases hr : st.registered (I.atomOfVertex v hv)
      · simp only [hr, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hf : st.familySFM (I.familyOf (I.atomOfVertex v hv)) <;> rfl
      · rfl
  · rfl

 theorem ownerPostOfferList_familySFMInv (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (cuts : ∀ f : Fin I.F, Finset ℕ) (h : OwnerFamilySFMInv D cert hmst I st cuts) :
    OwnerFamilySFMInv D cert hmst I (ownerPostOfferList D cert hmst I offers st).val cuts := by
  induction offers generalizing st with
  | nil => exact h
  | cons offer rest ih => exact ih _ (ownerPostPending_familySFMInv D cert hmst I _ _ st cuts h)

 theorem ownerProcessEmissionLog_familySFMInv (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ f : Fin I.F, Finset ℕ)
    (h : OwnerFamilySFMInv D cert hmst I st cuts) :
    OwnerFamilySFMInv D cert hmst I (ownerProcessEmissionLog D cert hmst I a events st).val cuts := by
  induction events generalizing st with
  | nil => exact h
  | cons event rest ih => exact ih _ (ownerPostOfferList_familySFMInv D cert hmst I _ st cuts h)

 theorem ownerVisitAtomCell_familySFMInv (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (cuts : ∀ f : Fin I.F, Finset ℕ) (h : OwnerFamilySFMInv D cert hmst I st cuts) :
    OwnerFamilySFMInv D cert hmst I (ownerVisitAtomCell D cert hmst I a lo hi st).val cuts := by
  unfold ownerVisitAtomCell
  simp only [Comp.bind_val', Comp.emit_val]
  cases hs : st.localState a with
  | none => exact h
  | some localSt =>
    simp only [Comp.bind_val', Comp.emit_val]
    exact ownerProcessEmissionLog_familySFMInv D cert hmst I a _ _ cuts ⟨h.vc,h.valid⟩
 theorem ownerFamilySFMInv_replace (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ f : Fin I.F, Finset ℕ)
    (h : OwnerFamilySFMInv D cert hmst I st cuts) (f : Fin I.F)
    (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f)) (newcuts : Finset ℕ)
    (hc : ValidCuts (I.familySize f) newcuts)
    (hv : splitFindminSFM.Valid sfm (st.familyKeys f) newcuts) :
    OwnerFamilySFMInv D cert hmst I
      {st with familySFM := Function.update st.familySFM f (some sfm)}
      (Function.update cuts f newcuts) := by
  constructor
  · intro g
    by_cases hg : g = f
    · subst g; simpa only [Function.update_self] using hc
    · simpa only [Function.update_of_ne hg] using h.vc g
  · intro g sfm' hs
    by_cases hg : g = f
    · subst g
      simp only [Function.update_self] at hs ⊢
      cases Option.some.inj hs
      exact hv
    · simpa only [Function.update_of_ne hg] using
        h.valid g sfm' (by simpa only [Function.update_of_ne hg] using hs)

 theorem ownerRegisterAtom_familySFMInv (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ f : Fin I.F, Finset ℕ)
    (h : OwnerFamilySFMInv D cert hmst I st cuts)
    (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hsfm : st.familySFM f = some sfm)
    (hrun : FamilyPieceValid (cuts f) (.unreg lo hi : EvalPiece (I.familySize f)))
    (hlo : lo ≤ pos.val) (hhi : pos.val ≤ hi) :
    OwnerFamilySFMInv D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2
      (Function.update cuts f (familySplitCuts (cuts f) lo hi pos.val)) := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with
      registered := Function.update st.registered a true
      deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ)}
  let cuts1 := if lo < pos.val then insert pos.val (cuts f) else cuts f
  let sfm1 := (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm).val
  let sfm2 := (if hp : pos.val < hi ∧ pos.val+1 < I.familySize f then
    splitFindminSFM.split sfm1 ⟨pos.val+1,hp.2⟩ else Comp.pure sfm1).val
  have hh : hi < I.familySize f := by
    have hb := hrun.bounds
    simpa only [familyPieceHi] using hb.2
  have hfresh := family_run_fresh hrun pos hlo hhi
  have hs1 : ValidCuts (I.familySize f) cuts1 ∧ splitFindminSFM.Valid sfm1 (st.familyKeys f) cuts1 := by
    by_cases hp : lo < pos.val
    · simp only [cuts1,sfm1,hp,↓reduceIte]
      exact ⟨validCuts_insert (h.vc f) (by omega) pos.isLt,
        splitFindminSFM.split_valid sfm _ _ pos (h.vc f) (h.valid f sfm hsfm) (by omega) (hfresh.1 hp)⟩
    · simpa only [cuts1,sfm1,hp,↓reduceIte,Comp.pure_val] using ⟨h.vc f,h.valid f sfm hsfm⟩
  have hs2 : ValidCuts (I.familySize f) (familySplitCuts (cuts f) lo hi pos.val) ∧
      splitFindminSFM.Valid sfm2 (st.familyKeys f) (familySplitCuts (cuts f) lo hi pos.val) := by
    by_cases hp : pos.val < hi
    · have hpN : pos.val+1 < I.familySize f := by omega
      have hnot : pos.val+1 ∉ cuts1 := by
        by_cases hp1 : lo < pos.val
        · simpa only [cuts1,hp1,↓reduceIte] using hfresh.2 hp
        · intro hm
          have hm' : pos.val+1 ∈ insert pos.val (cuts f) := by
            apply Finset.mem_insert_of_mem
            simpa only [cuts1,hp1,↓reduceIte] using hm
          exact hfresh.2 hp hm'
      have hcond : pos.val < hi ∧ pos.val+1 < I.familySize f := ⟨hp,hpN⟩
      have heqc : familySplitCuts (cuts f) lo hi pos.val = insert (pos.val+1) cuts1 := by
        simp only [familySplitCuts,if_pos hp]; rfl
      have heqs : sfm2 = (splitFindminSFM.split sfm1 ⟨pos.val+1,hpN⟩).val := by
        simp only [sfm2,dif_pos hcond]
      rw [heqc,heqs]
      exact ⟨validCuts_insert hs1.1 (by omega) hpN,
        splitFindminSFM.split_valid sfm1 _ _ ⟨pos.val+1,hpN⟩ hs1.1 hs1.2 (by omega : 0 < pos.val+1) hnot⟩
    · have hno : ¬ (pos.val < hi ∧ pos.val+1 < I.familySize f) := fun hh => hp hh.1
      have heqc : familySplitCuts (cuts f) lo hi pos.val = cuts1 := by
        simp only [familySplitCuts,if_neg hp]; rfl
      have heqs : sfm2 = sfm1 := by simp only [sfm2,dif_neg hno,Comp.pure_val]
      rw [heqc,heqs]
      exact hs1
  let st2 : OwnerSchedulerState D cert hmst I :=
    {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  let cuts2 := Function.update cuts f (familySplitCuts (cuts f) lo hi pos.val)
  have h1 : OwnerFamilySFMInv D cert hmst I st1 cuts := ⟨h.vc,h.valid⟩
  have h2 : OwnerFamilySFMInv D cert hmst I st2 cuts2 :=
    ownerFamilySFMInv_replace D cert hmst I st1 cuts h1 f sfm2 _ hs2.1 hs2.2
  let leftStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if hp : lo < pos.val then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val-1,by omega⟩))
        (max right (z + I.diameter a + I.gap f (pos.val-1))) s
    else Comp.pure s
  let rightStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if hp : pos.val < hi ∧ pos.val+1 < I.familySize f then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val+1,hp.2⟩))
        (max right (z + I.diameter a + I.gap f pos.val)) s
    else Comp.pure s
  have hleft : ∀ s, OwnerFamilySFMInv D cert hmst I s cuts2 →
      OwnerFamilySFMInv D cert hmst I (leftStep s).val cuts2 := by
    intro s hs
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_familySFMInv D cert hmst I _ _ s cuts2 hs
    · exact hs
  have hright : ∀ s, OwnerFamilySFMInv D cert hmst I s cuts2 →
      OwnerFamilySFMInv D cert hmst I (rightStep s).val cuts2 := by
    intro s hs
    dsimp only [rightStep]
    split_ifs
    · exact ownerPostPending_familySFMInv D cert hmst I _ _ s cuts2 hs
    · exact hs
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    simp only [ownerRegisterAtom, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
      Comp.realAdd_val, Comp.realMax_val, Comp.pure_val, st1, st2, sfm1, sfm2, a, leftStep, rightStep, hsfm]
    split_ifs <;> simp_all only [Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.pure_val]
  rw [heq]
  exact hright _ (hleft st2 h2)

 theorem ownerPostOfferList_registered (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostOfferList D cert hmst I offers st).val.registered = st.registered := by
  induction offers generalizing st with
  | nil => rfl
  | cons offer rest ih => exact (ih _).trans (ownerPostPending_registered D cert hmst I _ _ st)

 theorem ownerProcessEmissionLog_registered (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I) :
    (ownerProcessEmissionLog D cert hmst I a events st).val.registered = st.registered := by
  induction events generalizing st with
  | nil => rfl
  | cons event rest ih => exact (ih _).trans (ownerPostOfferList_registered D cert hmst I _ st)

 theorem ownerVisitAtomCell_registered (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    (ownerVisitAtomCell D cert hmst I a lo hi st).val.registered = st.registered := by
  unfold ownerVisitAtomCell
  simp only [Comp.bind_val',Comp.emit_val]
  cases hs : st.localState a with
  | none => rfl
  | some localSt =>
    simp only [Comp.bind_val',Comp.emit_val]
    exact ownerProcessEmissionLog_registered D cert hmst I a _ _

 theorem ownerPostOfferList_pieces (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostOfferList D cert hmst I offers st).val.pieces = st.pieces := by
  induction offers generalizing st with
  | nil => rfl
  | cons offer rest ih => exact (ih _).trans (ownerPostPending_pieces D cert hmst I _ _ st)

 theorem ownerProcessEmissionLog_pieces (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I) :
    (ownerProcessEmissionLog D cert hmst I a events st).val.pieces = st.pieces := by
  induction events generalizing st with
  | nil => rfl
  | cons event rest ih => exact (ih _).trans (ownerPostOfferList_pieces D cert hmst I _ st)

 theorem ownerVisitAtomCell_pieces (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    (ownerVisitAtomCell D cert hmst I a lo hi st).val.pieces = st.pieces := by
  unfold ownerVisitAtomCell
  simp only [Comp.bind_val',Comp.emit_val]
  cases hs : st.localState a with
  | none => rfl
  | some localSt =>
    simp only [Comp.bind_val',Comp.emit_val]
    exact ownerProcessEmissionLog_pieces D cert hmst I a _ _

 theorem ownerRegisterAtom_pieces (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.1 = familySplitPieces lo hi pos := by
  simp only [ownerRegisterAtom,Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val,familySplitPieces]

 theorem ownerRegisterAtom_registered (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2.registered =
      Function.update st.registered (I.familyOrder f pos) true := by
  simp only [ownerRegisterAtom,Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val]
  cases hs : st.familySFM f <;>
    simp only [hs,Comp.bind_val',Comp.emitN_val,Comp.emit_val,Comp.pure_val]
  all_goals split_ifs <;> simp_all only [Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val,ownerPostPending_registered]

 theorem ownerRegisterAtom_statePieces (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2.pieces = st.pieces := by
  simp only [ownerRegisterAtom,Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val]
  cases hs : st.familySFM f <;>
    simp only [hs,Comp.bind_val',Comp.emitN_val,Comp.emit_val,Comp.pure_val]
  all_goals split_ifs <;> simp_all only [Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val,ownerPostPending_pieces]

/-- Registered singleton pieces and unregistered runs agree with the persistent
registration bits. Dropped registered pieces need no converse membership. -/
def OwnerFamilyRegistration (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F)
    (pieces : List (EvalPiece (I.familySize f))) : Prop :=
  ∀ p ∈ pieces, match p with
  | .reg i => st.registered (I.familyOrder f i) = true
  | .unreg lo hi => ∀ i : Fin (I.familySize f), lo ≤ i.val → i.val ≤ hi →
      st.registered (I.familyOrder f i) = false

 theorem OwnerFamilyRegistration.sublist {I : OwnerSchedulerIndex D cert hmst}
    {st : OwnerSchedulerState D cert hmst I} {f : Fin I.F}
    {xs ys : List (EvalPiece (I.familySize f))}
    (h : OwnerFamilyRegistration D cert hmst I st f ys) (hs : xs.Sublist ys) :
    OwnerFamilyRegistration D cert hmst I st f xs := fun p hp => h p (hs.subset hp)

 theorem OwnerFamilyRegistration.append {I : OwnerSchedulerIndex D cert hmst}
    {st : OwnerSchedulerState D cert hmst I} {f : Fin I.F}
    {xs ys : List (EvalPiece (I.familySize f))}
    (hx : OwnerFamilyRegistration D cert hmst I st f xs)
    (hy : OwnerFamilyRegistration D cert hmst I st f ys) :
    OwnerFamilyRegistration D cert hmst I st f (xs ++ ys) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hx p hp
  · exact hy p hp

 theorem OwnerFamilyRegistration.of_registered_eq {I : OwnerSchedulerIndex D cert hmst}
    {st st' : OwnerSchedulerState D cert hmst I} {f : Fin I.F}
    {xs : List (EvalPiece (I.familySize f))}
    (h : OwnerFamilyRegistration D cert hmst I st f xs) (he : st'.registered = st.registered) :
    OwnerFamilyRegistration D cert hmst I st' f xs := by
  unfold OwnerFamilyRegistration at h ⊢
  rw [he]
  exact h

 theorem ownerFamilyRegistration_update_away (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F) (pos : Fin (I.familySize f))
    (xs : List (EvalPiece (I.familySize f)))
    (h : OwnerFamilyRegistration D cert hmst I st f xs)
    (ha : ∀ p ∈ xs, pos.val < familyPieceLo p ∨ familyPieceHi p < pos.val) :
    OwnerFamilyRegistration D cert hmst I
      {st with registered := Function.update st.registered (I.familyOrder f pos) true} f xs := by
  intro p hp
  cases p with
  | reg i =>
    change Function.update st.registered (I.familyOrder f pos) true (I.familyOrder f i) = true
    by_cases he : I.familyOrder f i = I.familyOrder f pos
    · rw [he,Function.update_self]
    · rw [Function.update_of_ne he]
      exact h _ hp
  | unreg lo hi =>
    intro i hl hr
    have haway := ha (.unreg lo hi) hp
    simp only [familyPieceLo,familyPieceHi] at haway
    have hiNe : i ≠ pos := by intro he; subst i; omega
    have he : I.familyOrder f i ≠ I.familyOrder f pos := fun he => hiNe (I.familyOrder_inj f he)
    change Function.update st.registered (I.familyOrder f pos) true (I.familyOrder f i) = false
    rw [Function.update_of_ne he]
    exact h _ hp i hl hr

 theorem familySplitPieces_registration (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F) (lo hi : ℕ)
    (pos : Fin (I.familySize f)) (hl : lo ≤ pos.val) (hr : pos.val ≤ hi)
    (h : ∀ i : Fin (I.familySize f), lo ≤ i.val → i.val ≤ hi →
      st.registered (I.familyOrder f i) = false) :
    OwnerFamilyRegistration D cert hmst I
      {st with registered := Function.update st.registered (I.familyOrder f pos) true} f
      (familySplitPieces lo hi pos) := by
  intro p hp
  by_cases h1 : lo < pos.val <;> by_cases h2 : pos.val < hi <;>
    simp only [familySplitPieces,h1,h2,↓reduceIte,List.nil_append,List.cons_append,
      List.append_nil,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
  all_goals rcases hp with rfl | rfl | rfl
  all_goals try { exact Function.update_self _ _ _ }
  all_goals
    intro i hi1 hi2
    have hiNe : i ≠ pos := by intro he; subst i; omega
    have he : I.familyOrder f i ≠ I.familyOrder f pos := fun he => hiNe (I.familyOrder_inj f he)
    change Function.update st.registered (I.familyOrder f pos) true (I.familyOrder f i) = false
    rw [Function.update_of_ne he]
    exact h i (by omega) (by omega)

 theorem ownerFamilyRegistration_split_run (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F)
    (cuts : Finset ℕ) (pre rest : List (EvalPiece (I.familySize f))) (lo hi : ℕ)
    (pos : Fin (I.familySize f)) (hl : lo ≤ pos.val) (hr : pos.val ≤ hi)
    (hp : FamilyPiecesValid cuts (pre ++ .unreg lo hi :: rest))
    (hb : OwnerFamilyRegistration D cert hmst I st f (pre ++ .unreg lo hi :: rest)) :
    OwnerFamilyRegistration D cert hmst I
      {st with registered := Function.update st.registered (I.familyOrder f pos) true} f
      (pre ++ familySplitPieces lo hi pos ++ rest) := by
  have ho := List.pairwise_append.mp hp.ordered
  have ho2 := List.pairwise_cons.mp ho.2.1
  have hbpre : OwnerFamilyRegistration D cert hmst I st f pre :=
    fun p hm => hb p (List.mem_append_left _ hm)
  have hbrest : OwnerFamilyRegistration D cert hmst I st f rest :=
    fun p hm => hb p (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  have hpre := ownerFamilyRegistration_update_away D cert hmst I st f pos pre hbpre (by
    intro p hm
    have hh := ho.2.2 p hm (.unreg lo hi) (List.mem_cons_self ..)
    simp only [familyPieceLo] at hh
    exact Or.inr (by omega))
  have hrest := ownerFamilyRegistration_update_away D cert hmst I st f pos rest hbrest (by
    intro p hm
    have hh := ho2.1 p hm
    simp only [familyPieceHi] at hh
    exact Or.inl (by omega))
  have hsplit := familySplitPieces_registration D cert hmst I st f lo hi pos hl hr
    (hb (.unreg lo hi) (List.mem_append_right _ (List.mem_cons_self ..)))
  exact OwnerFamilyRegistration.append D cert hmst
    (OwnerFamilyRegistration.append D cert hmst hpre hsplit) hrest

end SSSP.Auxiliary
