import SSSP.Auxiliary.OwnerPendingInvariant
import SSSP.Auxiliary.OwnerFamilyStructural
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Every real native posting before registration gives an actual upper bound
on the receiving atom's stored family key. -/
theorem ownerPostPending_familyKey_le_offer (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) (value : ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (hready : OwnerStorageReady D cert hmst I st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hreg : st.registered (I.atomOfVertex v hv) = false) :
    (ownerPostPending D cert hmst I v value st).val.familyKeys
      (I.familyOf (I.atomOfVertex v hv)) (I.familyPos (I.atomOfVertex v hv)) ≤ (value : WithTop ℝ) := by
  let a := I.atomOfVertex v hv
  obtain ⟨s,hs⟩ := hready.local_present a
  obtain ⟨sfm,hfm⟩ := hready.family_present (I.familyOf a)
  obtain ⟨cuts,ghost,hsi,hgi⟩ := hstruct a s hs
  have htop : s.emitted (I.native v hv) = ⊤ := by
    by_contra he
    have hret := (hsi.emit_iff_leaf_ret (I.native v hv)).mp he
    rw [hu a hreg s hs _] at hret
    cases hret
  let s' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) s).val
  have hd := decreaseLeaf_spec hsi (I.native v hv) (value : WithTop ℝ)
  have hroot : s'.status (I.localRoot a) = .unopened := by
    rw [hd.2.2.1]
    exact hu a hreg s hs _
  have hmin := ownerLocal_minimum_le_all D cert hmst I a s' cuts hd.1 hroot (I.native v hv)
  have ht : s'.tent (I.native v hv) ≤ (value : WithTop ℝ) := by
    rw [hd.2.2.2.2.1 htop]
    exact min_le_right _ _
  have hbound := hmin.trans ht
  dsimp only [a,s'] at hs hfm hbound
  simp only [ownerPostPending,dif_pos hv,Comp.bind_val',Comp.emit_val,hs,hreg,Bool.false_eq_true,
    ↓reduceIte,hfm,Comp.emitN_val,KeyEntry.compWithTopMin_val,Function.update_self]
  exact (min_le_right _ _).trans hbound

/-- A concrete representative offer establishes the receiving family's
stored bound at that representative's own position. -/
theorem ownerPostPending_repKey_le_offer (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hready : OwnerStorageReady D cert hmst I st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hreg : st.registered a = false) :
    (ownerPostPending D cert hmst I (I.rep a) value st).val.familyKeys
      (I.familyOf a) (I.familyPos a) ≤ (value : WithTop ℝ) := by
  have hh := ownerPostPending_familyKey_le_offer D cert hmst I (I.rep a) (I.rep_nonroot a)
    value st hready hstruct hu (by rw [I.rep_atom]; exact hreg)
  have he := congrArg (fun c : Fin I.A =>
    (ownerPostPending D cert hmst I (I.rep a) value st).val.familyKeys (I.familyOf c) (I.familyPos c)) (I.rep_atom a)
  exact he ▸ hh

 theorem ownerPostPending_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostPending D cert hmst I v value st).val.familyKeys ≤ st.familyKeys := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val',Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => exact le_refl _
    | some s =>
      simp only [Comp.bind_val',Comp.emit_val]
      cases hr : st.registered (I.atomOfVertex v hv)
      · simp only [hr,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        cases hf : st.familySFM (I.familyOf (I.atomOfVertex v hv)) with
        | none => exact le_refl _
        | some sfm =>
          simp only [Comp.bind_val',Comp.emitN_val,KeyEntry.compWithTopMin_val]
          intro f p
          by_cases he : f = I.familyOf (I.atomOfVertex v hv)
          · subst f
            simp only [Function.update_self]
            by_cases hp : p = I.familyPos (I.atomOfVertex v hv)
            · subst p
              simp only [Function.update_self]
              exact min_le_left _ _
            · rw [Function.update_of_ne hp]
          · simp only [Function.update_of_ne he,le_refl]
      · exact le_refl _
  · exact le_refl _

 theorem ownerPostOfferList_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostOfferList D cert hmst I offers st).val.familyKeys ≤ st.familyKeys := by
  induction offers generalizing st with
  | nil => exact le_refl _
  | cons offer rest ih => exact (ih _).trans (ownerPostPending_familyKeys_mono D cert hmst I _ _ st)

 theorem ownerProcessEmissionLog_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I) :
    (ownerProcessEmissionLog D cert hmst I a events st).val.familyKeys ≤ st.familyKeys := by
  induction events generalizing st with
  | nil => exact le_refl _
  | cons event rest ih => exact (ih _).trans (ownerPostOfferList_familyKeys_mono D cert hmst I _ st)

 theorem ownerVisitAtomCell_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    (ownerVisitAtomCell D cert hmst I a lo hi st).val.familyKeys ≤ st.familyKeys := by
  simp only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val]
  cases hs : st.localState a with
  | none => exact le_refl _
  | some s =>
    simp only [Comp.bind_val',Comp.emit_val]
    exact ownerProcessEmissionLog_familyKeys_mono D cert hmst I a _ _
/-- Splitting a run changes only SFM metadata; its actual boundary postings
can only lower the stored family keys. -/
theorem ownerRegisterAtom_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2.familyKeys ≤ st.familyKeys := by
  cases hsf : st.familySFM f <;>
    simp only [ownerRegisterAtom, Comp.bind_val', Comp.realAdd_val, Comp.emitN_val, hsf]
  all_goals simp only [Comp.bind_val', Comp.emit_val, Comp.pure_val]
  all_goals
    split_ifs <;> simp only [Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.pure_val]
    all_goals
      first
      | exact le_refl _
      | exact ownerPostPending_familyKeys_mono D cert hmst I _ _ _
      | exact (ownerPostPending_familyKeys_mono D cert hmst I _ _ _).trans
          (ownerPostPending_familyKeys_mono D cert hmst I _ _ _)

/-- Stored family bounds persist through the complete actual cursor. -/
theorem ownerScanFamily_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (doneRev todo : List (EvalPiece (I.familySize f)))
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerScanFamily D cert hmst I f left right fuel doneRev todo st).val.2.familyKeys ≤ st.familyKeys := by
  induction fuel generalizing doneRev todo st with
  | zero => exact le_refl _
  | succ fuel ih =>
    cases todo with
    | nil => exact le_refl _
    | cons head rest =>
      cases head with
      | unreg lo hi =>
        simp only [ownerScanFamily]
        split_ifs with hlo
        · cases hsf : st.familySFM f with
          | none => exact ih _ _ _
          | some sfm =>
            simp only [Comp.bind_val']
            split
            · exact ih _ _ _
            · split_ifs
              · exact (ih _ _ _).trans (ownerRegisterAtom_familyKeys_mono D cert hmst I _ _ _ _ _ _ _)
              · exact ih _ _ _
        · exact ih _ _ _
      | reg pos =>
        simp only [ownerScanFamily, Comp.bind_val']
        split_ifs <;> exact (ih _ _ _).trans (ownerVisitAtomCell_familyKeys_mono D cert hmst I _ _ _ _)

theorem ownerRunActivation_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I) :
    (ownerRunActivation D cert hmst I cell st).val.familyKeys ≤ st.familyKeys := by
  exact ownerScanFamily_familyKeys_mono D cert hmst I _ _ _ _ _ _ _

theorem ownerRunActivationList_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (cells : List (OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerRunActivationList D cert hmst I cells st).val.familyKeys ≤ st.familyKeys := by
  induction cells generalizing st with
  | nil => exact le_refl _
  | cons cell rest ih => exact (ih _).trans (ownerRunActivation_familyKeys_mono D cert hmst I cell st)

theorem ownerRunMarkers_familyKeys_mono (I : OwnerSchedulerIndex D cert hmst)
    (markers : List (Fin I.M)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerRunMarkers D cert hmst I markers st).val.familyKeys ≤ st.familyKeys := by
  induction markers generalizing st with
  | nil => exact le_refl _
  | cons marker rest ih => exact (ih _).trans (ownerRunActivationList_familyKeys_mono D cert hmst I _ st)

end SSSP.Auxiliary
