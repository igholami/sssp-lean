import SSSP.Auxiliary.OwnerPendingInvariant
import SSSP.Auxiliary.OwnerFamilyInvariant
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def ownerFamilySlot (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    Σ f : Fin I.F, Fin (I.familySize f) := ⟨I.familyOf a,I.familyPos a⟩

theorem ownerFamilySlot_injective (I : OwnerSchedulerIndex D cert hmst) :
    Function.Injective (ownerFamilySlot D cert hmst I) := by
  intro a b h
  have hh := congrArg (fun s : Σ f : Fin I.F, Fin (I.familySize f) => I.familyOrder s.1 s.2) h
  simpa only [ownerFamilySlot,I.familyPos_spec] using hh

theorem ownerFamilyKeys_update_flat (I : OwnerSchedulerIndex D cert hmst)
    (keys : ∀ f : Fin I.F, Fin (I.familySize f) → WithTop ℝ)
    (a : Fin I.A) (value : WithTop ℝ) (s : Σ f : Fin I.F, Fin (I.familySize f)) :
    (Function.update keys (I.familyOf a)
      (Function.update (keys (I.familyOf a)) (I.familyPos a) value)) s.1 s.2 =
    Function.update (fun s : Σ f : Fin I.F, Fin (I.familySize f) => keys s.1 s.2)
      (ownerFamilySlot D cert hmst I a) value s := by
  rcases s with ⟨f,p⟩
  by_cases hf : f = I.familyOf a
  · subst f
    by_cases hp : p = I.familyPos a
    · subst p
      simp only [ownerFamilySlot,Function.update_self]
    · have hne : (⟨I.familyOf a,p⟩ : Σ f : Fin I.F, Fin (I.familySize f)) ≠
          ownerFamilySlot D cert hmst I a := by
        intro h
        have hh : p = I.familyPos a := by cases h; rfl
        exact hp hh
      simp only [Function.update_self,Function.update_of_ne hp,Function.update_of_ne hne]
  · have hne : (⟨f,p⟩ : Σ f : Fin I.F, Fin (I.familySize f)) ≠ ownerFamilySlot D cert hmst I a := by
      intro h
      exact hf (congrArg Sigma.fst h)
    simp only [Function.update_of_ne hf,Function.update_of_ne hne]

/-- Every unregistered family key lower-bounds its atom's pending labels. -/
def OwnerPendingLower (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a, st.registered a = false → ∀ localSt, st.localState a = some localSt →
    ∀ x, st.familyKeys (I.familyOf a) (I.familyPos a) ≤ localSt.tent x

theorem ownerPendingLower_local_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerPendingLower D cert hmst I st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hb : ∀ x, st.registered a = false → st.familyKeys (I.familyOf a) (I.familyPos a) ≤ localSt.tent x) :
    OwnerPendingLower D cert hmst I
      {st with localState := Function.update st.localState a (some localSt)} := by
  intro b hreg s hslot x
  by_cases hba : b = a
  · subst b
    simp only [Function.update_self] at hslot
    cases hslot
    exact hb x hreg
  · simp only [Function.update_of_ne hba] at hslot
    exact hf b hreg s hslot x

theorem ownerPendingLower_local_key_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerPendingLower D cert hmst I st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a) (value : WithTop ℝ)
    (hb : ∀ x, st.registered a = false → value ≤ localSt.tent x) :
    OwnerPendingLower D cert hmst I
      {st with
        localState := Function.update st.localState a (some localSt)
        familyKeys := Function.update st.familyKeys (I.familyOf a)
          (Function.update (st.familyKeys (I.familyOf a)) (I.familyPos a) value)} := by
  intro b hreg s hslot x
  by_cases hba : b = a
  · subst b
    simp only [Function.update_self] at hslot
    cases hslot
    simpa only [Function.update_self] using hb x hreg
  · simp only [Function.update_of_ne hba] at hslot
    have hne : ownerFamilySlot D cert hmst I b ≠ ownerFamilySlot D cert hmst I a :=
      fun h => hba (ownerFamilySlot_injective D cert hmst I h)
    change (Function.update st.familyKeys (I.familyOf a)
      (Function.update (st.familyKeys (I.familyOf a)) (I.familyPos a) value))
      (I.familyOf b) (I.familyPos b) ≤ s.tent x
    change (Function.update st.familyKeys (I.familyOf a)
      (Function.update (st.familyKeys (I.familyOf a)) (I.familyPos a) value))
      (ownerFamilySlot D cert hmst I b).1 (ownerFamilySlot D cert hmst I b).2 ≤ s.tent x
    rw [ownerFamilyKeys_update_flat D cert hmst I st.familyKeys a value
      (ownerFamilySlot D cert hmst I b), Function.update_of_ne hne]
    exact hf b hreg s hslot x

theorem ownerPostPending_pendingLower (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st)
    (hf : OwnerPendingLower D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hs : OwnerLocalStructural D cert hmst I st) :
    OwnerPendingLower D cert hmst I (ownerPostPending D cert hmst I v value st).val := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val',Comp.emit_val]
    cases hslot : st.localState (I.atomOfVertex v hv) with
    | none => exact hf
    | some localSt =>
      simp only [Comp.bind_val',Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      let st1 : OwnerSchedulerState D cert hmst I :=
        {st with localState := Function.update st.localState a (some localSt')}
      cases hreg : st.registered a
      · simp only [hreg,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        obtain ⟨fm,hfm⟩ := hr.family_present (I.familyOf a)
        dsimp only [a] at hfm
        simp only [hfm,Comp.bind_val',Comp.emitN_val,KeyEntry.compWithTopMin_val]
        obtain ⟨cuts,ghost,hstruct,hghost⟩ := hs a localSt hslot
        have hs' : StructInv (I.bundle a).onh cuts localSt' (fun _ => False) :=
          (decreaseLeaf_spec hstruct _ _).1
        have hopen : localSt'.status (I.localRoot a) = .unopened := by
          rw [decreaseLeaf_status_eq]
          exact hu a hreg localSt hslot _
        have hmin := ownerLocal_minimum_le_all D cert hmst I a localSt' cuts hs' hopen
        apply ownerPendingLower_local_key_update D cert hmst I st hf a localSt'
        intro x _
        exact (min_le_right _ _).trans (hmin x)
      · have hp : OwnerPendingLower D cert hmst I st1 :=
          ownerPendingLower_local_update D cert hmst I st hf a localSt' (by
            intro x hfalse
            rw [hreg] at hfalse
            cases hfalse)
        exact hp
  · exact hf

theorem ownerPendingLower_cleanBefore (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerPendingLower D cert hmst I st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hs : st.localState a = some localSt) (hu : st.registered a = false)
    (lo z : ℝ) (hlo : lo ≤ z)
    (hz : st.familyKeys (I.familyOf a) (I.familyPos a) = (z : WithTop ℝ)) :
    CleanBefore localSt (I.localRoot a) lo := by
  intro x hactive
  have h := hf a hu localSt hs x
  rw [hz] at h
  exact (WithTop.coe_le_coe.mpr hlo).trans h


theorem ownerPostOfferList_pendingLower (I : OwnerSchedulerIndex D cert hmst)
    (items : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (hf : OwnerPendingLower D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st) (hs : OwnerLocalStructural D cert hmst I st) :
    OwnerPendingLower D cert hmst I (ownerPostOfferList D cert hmst I items st).val := by
  induction items generalizing st with
  | nil => exact hf
  | cons offer rest ih =>
    exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr)
      (ownerPostPending_pendingLower D cert hmst I _ _ st hr hf hu hs)
      (ownerPostPending_unregisteredUnopened D cert hmst I _ _ st hu)
      (ownerPostPending_localStructural D cert hmst I _ _ st hs)

theorem ownerSeedUpperBounds_pendingLower (I : OwnerSchedulerIndex D cert hmst)
    (items : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (hf : OwnerPendingLower D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st) (hs : OwnerLocalStructural D cert hmst I st) :
    OwnerPendingLower D cert hmst I (ownerSeedUpperBounds D cert hmst I items st).val := by
  induction items generalizing st with
  | nil => exact hf
  | cons v rest ih =>
    exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr)
      (ownerPostPending_pendingLower D cert hmst I _ _ st hr hf hu hs)
      (ownerPostPending_unregisteredUnopened D cert hmst I _ _ st hu)
      (ownerPostPending_localStructural D cert hmst I _ _ st hs)

theorem ownerSeedRootEdges_pendingLower (I : OwnerSchedulerIndex D cert hmst)
    (items : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (hf : OwnerPendingLower D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st) (hs : OwnerLocalStructural D cert hmst I st) :
    OwnerPendingLower D cert hmst I (ownerSeedRootEdges D cert hmst I items st).val := by
  induction items generalizing st with
  | nil => exact hf
  | cons e rest ih =>
    exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr)
      (ownerPostPending_pendingLower D cert hmst I _ _ st hr hf hu hs)
      (ownerPostPending_unregisteredUnopened D cert hmst I _ _ st hu)
      (ownerPostPending_localStructural D cert hmst I _ _ st hs)

theorem ownerProcessEmissionLog_pendingLower (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (hf : OwnerPendingLower D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st) (hs : OwnerLocalStructural D cert hmst I st) :
    OwnerPendingLower D cert hmst I (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact hf
  | cons event rest ih =>
    exact ih _ (ownerPostOfferList_storageReady D cert hmst I _ st hr)
      (ownerPostOfferList_pendingLower D cert hmst I _ st hr hf hu hs)
      (ownerPostOfferList_unregisteredUnopened D cert hmst I _ st hu)
      (ownerPostOfferList_localStructural D cert hmst I _ st hs)

def OwnerTentTop (I : OwnerSchedulerIndex D cert hmst) (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a localSt, st.localState a = some localSt → ∀ x, localSt.tent x = ⊤

theorem ownerTentTop_local_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerTentTop D cert hmst I st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a) (ht : ∀ x, localSt.tent x = ⊤) :
    OwnerTentTop D cert hmst I {st with localState := Function.update st.localState a (some localSt)} := by
  intro b s hslot x
  by_cases hba : b = a
  · subst b
    simp only [Function.update_self] at hslot
    cases hslot
    exact ht x
  · simp only [Function.update_of_ne hba] at hslot
    exact hf b s hslot x

theorem ownerInitializeLocals_tentTop (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I) (hf : OwnerTentTop D cert hmst I st) :
    OwnerTentTop D cert hmst I (ownerInitializeLocals D cert hmst I as st).val := by
  induction as generalizing st with
  | nil => exact hf
  | cons a rest ih =>
    obtain ⟨cuts,hs,ht,he,hst,hc⟩ := initEvalState_spec (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)
    exact ih _ (ownerTentTop_local_update D cert hmst I st hf a _ (fun x => congrFun ht x))

/-- Concrete allocation and seed posting establish the family lower bound. -/
theorem ownerInitialize_pendingLower (I : OwnerSchedulerIndex D cert hmst) :
    OwnerPendingLower D cert hmst I (ownerInitialize D cert hmst I).val := by
  let st0 := ownerEmptyState D cert hmst I
  let st1 := (ownerInitializeLocals D cert hmst I (List.finRange I.A) st0).val
  let st2 := (ownerInitializeFamilies D cert hmst I (List.finRange I.F) st1).val
  have hslotsL := ownerInitializeLocals_slots D cert hmst I (List.finRange I.A) st0
  have hslotsF := ownerInitializeFamilies_slots D cert hmst I (List.finRange I.F) st1
  have hr : OwnerStorageReady D cert hmst I st2 := by
    constructor
    · intro a
      dsimp only [st2]
      rw [hslotsF.2.2]
      exact hslotsL.1 a (List.mem_finRange a)
    · intro f
      exact hslotsF.1 f (List.mem_finRange f)
  have he : OwnerLocalStructural D cert hmst I st0 := by intro a s h; cases h
  have hue : OwnerUnregisteredUnopened D cert hmst I st0 := by intro a ha s h; cases h
  have hte : OwnerTentTop D cert hmst I st0 := by intro a s h; cases h
  have hs : OwnerLocalStructural D cert hmst I st2 :=
    ownerInitializeFamilies_localStructural D cert hmst I _ _
      (ownerInitializeLocals_localStructural D cert hmst I _ _ he)
  have hu : OwnerUnregisteredUnopened D cert hmst I st2 :=
    ownerInitializeFamilies_unregisteredUnopened D cert hmst I _ _
      (ownerInitializeLocals_unregisteredUnopened D cert hmst I _ _ hue)
  have ht1 : OwnerTentTop D cert hmst I st1 := ownerInitializeLocals_tentTop D cert hmst I _ _ hte
  have ht2 : OwnerTentTop D cert hmst I st2 := by
    intro a localSt hslot x
    rw [hslotsF.2.2] at hslot
    exact ht1 a localSt hslot x
  have hf : OwnerPendingLower D cert hmst I st2 := by
    intro a ha localSt hslot x
    have hkeys : st2.familyKeys (I.familyOf a) (I.familyPos a) = ⊤ := by
      dsimp only [st2]
      rw [ownerInitializeFamilies_familyKeys_eq]
      dsimp only [st1]
      rw [ownerInitializeLocals_familyKeys_eq]
      rfl
    rw [hkeys,ht2 a localSt hslot x]
  exact ownerSeedRootEdges_pendingLower D cert hmst I _ _
    (ownerSeedUpperBounds_storageReady D cert hmst I _ st2 hr)
    (ownerSeedUpperBounds_pendingLower D cert hmst I _ st2 hr hf hu hs)
    (ownerSeedUpperBounds_unregisteredUnopened D cert hmst I _ st2 hu)
    (ownerSeedUpperBounds_localStructural D cert hmst I _ st2 hs)

theorem ownerFamilySlot_order (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (p : Fin (I.familySize f)) :
    ownerFamilySlot D cert hmst I (I.familyOrder f p) = ⟨f,p⟩ := by
  have hf := I.familyOf_order f p
  generalize ha : I.familyOrder f p = a at hf ⊢
  subst f
  have hp : I.familyPos a = p :=
    I.familyOrder_inj (I.familyOf a) ((I.familyPos_spec a).trans ha.symm)
  simp only [ownerFamilySlot,hp]

theorem ownerFamily_key_order (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F) (p : Fin (I.familySize f)) :
    st.familyKeys (I.familyOf (I.familyOrder f p)) (I.familyPos (I.familyOrder f p)) =
      st.familyKeys f p := by
  exact congrArg (fun s : Σ f : Fin I.F, Fin (I.familySize f) => st.familyKeys s.1 s.2)
    (ownerFamilySlot_order D cert hmst I f p)

end SSSP.Auxiliary
