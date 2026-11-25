import SSSP.Auxiliary.OwnerFamilyScan
import SSSP.Auxiliary.OwnerFamilyCursorMetadata
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Persistent family representation invariants at activation boundaries. -/
def OwnerFamilyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∃ cuts, OwnerFamilySFMInv D cert hmst I st cuts ∧
    (∀ f, FamilyPiecesValid (cuts f) (st.pieces f)) ∧
    (∀ f, OwnerFamilyRegistration D cert hmst I st f (st.pieces f)) ∧
    OwnerUnregisteredUnopened D cert hmst I st

set_option maxHeartbeats 0 in
theorem ownerRunActivation_familyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    OwnerFamilyStateInv D cert hmst I (ownerRunActivation D cert hmst I cell st).val := by
  obtain ⟨cuts,hs,hp,hb,hu⟩ := h
  let f := cell.family
  let fuel := 4 * I.familySize f + 2
  let res := (ownerScanFamily D cert hmst I f cell.left cell.right fuel [] (st.pieces f) st).val
  obtain ⟨cuts',hs',hp',hb',hu',hother⟩ := ownerScanFamily_structural D cert hmst I f cell.left cell.right
    fuel [] (st.pieces f) st cuts hs (by simpa using hp f) (by simpa using hb f) hu
  have hpieces := ownerScanFamily_statePieces D cert hmst I f cell.left cell.right fuel [] (st.pieces f) st
  change OwnerFamilyStateInv D cert hmst I {res.2 with pieces := Function.update res.2.pieces f res.1}
  refine ⟨cuts',⟨hs'.vc,hs'.valid⟩,?_,?_,hu'⟩
  · intro g
    by_cases hg : g = f
    · subst g
      simpa only [Function.update_self] using hp'
    · change FamilyPiecesValid (cuts' g) (Function.update res.2.pieces f res.1 g)
      rw [Function.update_of_ne hg,hpieces,hother g hg]
      exact hp g
  · intro g
    change OwnerFamilyRegistration D cert hmst I res.2 g (Function.update res.2.pieces f res.1 g)
    by_cases hg : g = f
    · subst g
      simpa only [Function.update_self] using hb'
    · rw [Function.update_of_ne hg,hpieces]
      intro piece hm
      cases piece with
      | reg i =>
        have he := ownerScanFamily_registered_outside D cert hmst I f cell.left cell.right fuel [] (st.pieces f) st
          (I.familyOrder g i) (by simpa only [I.familyOf_order] using hg)
        change res.2.registered (I.familyOrder g i) = true
        rw [he]
        exact hb g (.reg i) hm
      | unreg lo hi =>
        intro i hl hr
        have he := ownerScanFamily_registered_outside D cert hmst I f cell.left cell.right fuel [] (st.pieces f) st
          (I.familyOrder g i) (by simpa only [I.familyOf_order] using hg)
        change res.2.registered (I.familyOrder g i) = false
        rw [he]
        exact hb g (.unreg lo hi) hm i hl hr

 theorem ownerRunActivationList_familyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (cells : List (OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    OwnerFamilyStateInv D cert hmst I (ownerRunActivationList D cert hmst I cells st).val := by
  induction cells generalizing st with
  | nil => exact h
  | cons cell rest ih => exact ih _ (ownerRunActivation_familyStateInv D cert hmst I cell st h)

 theorem ownerRunMarkers_familyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (markers : List (Fin I.M)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    OwnerFamilyStateInv D cert hmst I (ownerRunMarkers D cert hmst I markers st).val := by
  induction markers generalizing st with
  | nil => exact h
  | cons marker rest ih => exact ih _ (ownerRunActivationList_familyStateInv D cert hmst I _ st h)
 theorem ownerPostPending_familyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (d : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    OwnerFamilyStateInv D cert hmst I (ownerPostPending D cert hmst I v d st).val := by
  obtain ⟨cuts,hs,hp,hb,hu⟩ := h
  refine ⟨cuts,ownerPostPending_familySFMInv D cert hmst I v d st cuts hs,?_,?_,
    ownerPostPending_unregisteredUnopened D cert hmst I v d st hu⟩
  · intro f
    simpa only [ownerPostPending_pieces] using hp f
  · intro f
    have hh := OwnerFamilyRegistration.of_registered_eq D cert hmst (hb f)
      (ownerPostPending_registered D cert hmst I v d st)
    simpa only [ownerPostPending_pieces] using hh

 theorem ownerSeedUpperBounds_familyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    OwnerFamilyStateInv D cert hmst I (ownerSeedUpperBounds D cert hmst I vs st).val := by
  induction vs generalizing st with
  | nil => exact h
  | cons v rest ih => exact ih _ (ownerPostPending_familyStateInv D cert hmst I _ _ st h)

 theorem ownerSeedRootEdges_familyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    OwnerFamilyStateInv D cert hmst I (ownerSeedRootEdges D cert hmst I es st).val := by
  induction es generalizing st with
  | nil => exact h
  | cons e rest ih => exact ih _ (ownerPostPending_familyStateInv D cert hmst I _ _ st h)

 theorem ownerEmptyState_familyStateInv (I : OwnerSchedulerIndex D cert hmst) :
    OwnerFamilyStateInv D cert hmst I (ownerEmptyState D cert hmst I) := by
  refine ⟨fun _ => ∅,⟨fun f => validCuts_empty _,?_⟩,?_,?_,?_⟩
  · intro f sfm hs; cases hs
  · intro f
    refine ⟨?_, .nil⟩
    intro p hp
    cases hp
  · intro f p hp; cases hp
  · intro a ha localSt hs; cases hs

 theorem ownerInitializeLocals_familyFields (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerInitializeLocals D cert hmst I as st).val.familySFM = st.familySFM ∧
    (ownerInitializeLocals D cert hmst I as st).val.familyKeys = st.familyKeys ∧
    (ownerInitializeLocals D cert hmst I as st).val.pieces = st.pieces ∧
    (ownerInitializeLocals D cert hmst I as st).val.registered = st.registered := by
  induction as generalizing st with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a rest ih => exact ih _

 theorem ownerInitializeLocals_familyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    OwnerFamilyStateInv D cert hmst I (ownerInitializeLocals D cert hmst I as st).val := by
  obtain ⟨cuts,hs,hp,hb,hu⟩ := h
  obtain ⟨hfm,hkey,hpiece,hreg⟩ := ownerInitializeLocals_familyFields D cert hmst I as st
  refine ⟨cuts,⟨hs.vc,?_⟩,?_,?_,ownerInitializeLocals_unregisteredUnopened D cert hmst I as st hu⟩
  · intro f sfm hh
    rw [hkey]
    exact hs.valid f sfm (by simpa only [hfm] using hh)
  · intro f
    simpa only [hpiece] using hp f
  · intro f
    have hh := OwnerFamilyRegistration.of_registered_eq D cert hmst (hb f) hreg
    simpa only [hpiece] using hh

 theorem familyInitialPiece_valid (n : ℕ) (hn : 1 ≤ n) :
    FamilyPiecesValid ∅ [(.unreg 0 (n-1) : EvalPiece n)] := by
  refine ⟨?_,List.pairwise_singleton _ _⟩
  intro p hp
  have he := List.mem_singleton.mp hp
  subst p
  change ExactInterval n ∅ 0 (n-1+1)
  rw [Nat.sub_add_cancel hn]
  exact ⟨by omega,le_refl _,Or.inl rfl,Or.inl rfl,fun c hc _ => by cases hc⟩

set_option maxHeartbeats 0 in
theorem ownerInitializeFamilies_familyStateInv (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st)
    (hkeys : ∀ f, st.familyKeys f = fun _ => ⊤)
    (hfalse : ∀ a, st.registered a = false) :
    OwnerFamilyStateInv D cert hmst I (ownerInitializeFamilies D cert hmst I fs st).val := by
  induction fs generalizing st with
  | nil => exact h
  | cons f rest ih =>
    obtain ⟨cuts,hs,hp,hb,hu⟩ := h
    let fm := (splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)).val
    let st1 : OwnerSchedulerState D cert hmst I :=
      {st with familySFM := Function.update st.familySFM f (some fm)
               pieces := Function.update st.pieces f [.unreg 0 (I.familySize f-1)]}
    have hfvalid : splitFindminSFM.Valid fm (st.familyKeys f) ∅ := by
      rw [hkeys f]
      exact splitFindminSFM.init_valid _
    have hs1raw := ownerFamilySFMInv_replace D cert hmst I st cuts hs f fm ∅ (validCuts_empty _) hfvalid
    have hs1 : OwnerFamilySFMInv D cert hmst I st1 (Function.update cuts f ∅) := ⟨hs1raw.vc,hs1raw.valid⟩
    have h1 : OwnerFamilyStateInv D cert hmst I st1 := by
      refine ⟨Function.update cuts f ∅,hs1,?_,?_,hu⟩
      · intro g
        by_cases hg : g = f
        · subst g
          simpa only [st1,Function.update_self] using familyInitialPiece_valid (I.familySize f) (I.familySize_pos f)
        · simpa only [st1,Function.update_of_ne hg] using hp g
      · intro g
        by_cases hg : g = f
        · subst g
          intro p hm
          simp only [st1,Function.update_self,List.mem_singleton] at hm
          subst p
          intro i hl hr
          exact hfalse _
        · have hh : OwnerFamilyRegistration D cert hmst I st1 g (st.pieces g) := by
            intro p hm
            exact hb g p hm
          simpa only [st1,Function.update_of_ne hg] using hh
    exact ih st1 h1 hkeys hfalse

 theorem ownerInitialize_familyStateInv (I : OwnerSchedulerIndex D cert hmst) :
    OwnerFamilyStateInv D cert hmst I (ownerInitialize D cert hmst I).val := by
  let empty := ownerEmptyState D cert hmst I
  let localInit := (ownerInitializeLocals D cert hmst I (List.finRange I.A) empty).val
  have he := ownerEmptyState_familyStateInv D cert hmst I
  have hl := ownerInitializeLocals_familyStateInv D cert hmst I (List.finRange I.A) empty he
  obtain ⟨_,hkey,_,hreg⟩ := ownerInitializeLocals_familyFields D cert hmst I (List.finRange I.A) empty
  have hk : ∀ f, localInit.familyKeys f = fun _ => ⊤ := by intro f; rw [hkey]; rfl
  have hr : ∀ a, localInit.registered a = false := by intro a; rw [hreg]; rfl
  exact ownerSeedRootEdges_familyStateInv D cert hmst I _ _
    (ownerSeedUpperBounds_familyStateInv D cert hmst I _ _
      (ownerInitializeFamilies_familyStateInv D cert hmst I _ localInit hl hk hr))

end SSSP.Auxiliary
