import SSSP.Auxiliary.OwnerPendingLower
import SSSP.Auxiliary.OwnerInitialSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The dual pending-key bound: an unregistered atom's family key never lies
before its certified local clipping frontier. -/
def OwnerFamilyKeyClean (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a, st.registered a = false → (clock a : WithTop ℝ) ≤ st.familyKeys (I.familyOf a) (I.familyPos a)

theorem ownerFamilyKeyClean_key_update (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hc : OwnerFamilyKeyClean D cert hmst I clock st) (a : Fin I.A) (value : WithTop ℝ)
    (hv : st.registered a = false → (clock a : WithTop ℝ) ≤ value) :
    OwnerFamilyKeyClean D cert hmst I clock
      {st with familyKeys := (Function.update st.familyKeys (I.familyOf a)
        (Function.update (st.familyKeys (I.familyOf a)) (I.familyPos a) value))} := by
  intro b hb
  by_cases hba : b = a
  · subst b
    simpa only [Function.update_self] using hv hb
  · have hne : ownerFamilySlot D cert hmst I b ≠ ownerFamilySlot D cert hmst I a :=
      fun h => hba (ownerFamilySlot_injective D cert hmst I h)
    change (clock b : WithTop ℝ) ≤
      (Function.update st.familyKeys (I.familyOf a)
        (Function.update (st.familyKeys (I.familyOf a)) (I.familyPos a) value))
        (ownerFamilySlot D cert hmst I b).1 (ownerFamilySlot D cert hmst I b).2
    rw [ownerFamilyKeys_update_flat,Function.update_of_ne hne]
    exact hc b hb

theorem ownerUnopened_all_tent_ge (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (s : OwnerLocalState D cert hmst I a) (time : ℝ)
    (hu : ∀ X, s.status X = .unopened) (hc : CleanBefore s (I.localRoot a) time) :
    ∀ x, (time : WithTop ℝ) ≤ s.tent x := by
  intro x
  apply hc x
  exact ⟨I.localRoot_all a x,fun w _ _ => by rw [hu w]; intro h; cases h⟩

/-- A concrete local find-min key attains one of the represented tentative
labels, so a common tentative lower bound is a key lower bound. -/
theorem ownerLocal_minimum_ge (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (s : OwnerLocalState D cert hmst I a) (cuts : Finset ℕ)
    (hs : StructInv (I.bundle a).onh cuts s (fun _ => False)) (time : ℝ)
    (ht : ∀ x, (time : WithTop ℝ) ≤ s.tent x) :
    (time : WithTop ℝ) ≤ (splitFindminSFM.findMin s.sfm
      ⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩).val.key := by
  let p : Fin (I.bundle a).cap.D.N := ⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩
  let key := (splitFindminSFM.findMin s.sfm p).val
  have hfm := (splitFindminSFM.findMin_spec s.sfm
    (fun p => s.tent ((I.bundle a).onh.posLeaf p)) cuts p hs.vc hs.sfm_valid).1
  have hkey : key.key = s.tent ((I.bundle a).onh.posLeaf key.idx) := by
    dsimp only [key]
    rw [hfm]
    exact (rangeMin_key_spec (fun p => s.tent ((I.bundle a).onh.posLeaf p))
      (lt_of_le_of_lt (intervalLo_le cuts p.val)
        (lt_intervalHi (I.bundle a).cap.D.N cuts p.val p.isLt))
      (intervalHi_le (I.bundle a).cap.D.N cuts p.val p.isLt)).2.2
  exact (ht _).trans_eq hkey.symm

/-- Actual nonretroactive native posting preserves the dual key frontier. -/
theorem ownerPostPending_familyKeyClean (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (v : Fin (auxGraph D cert).n) (value : ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st)
    (hc : OwnerFamilyKeyClean D cert hmst I clock st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hs : OwnerLocalStructural D cert hmst I st)
    (hclean : ∀ a s, st.localState a = some s → CleanBefore s (I.localRoot a) (clock a))
    (htime : ∀ hv : v ≠ auxRoot D cert, clock (I.atomOfVertex v hv) ≤ value) :
    OwnerFamilyKeyClean D cert hmst I clock (ownerPostPending D cert hmst I v value st).val := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val',Comp.emit_val]
    cases hslot : st.localState (I.atomOfVertex v hv) with
    | none => exact hc
    | some localSt =>
      simp only [Comp.bind_val',Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      cases hreg : st.registered a
      · simp only [hreg,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        obtain ⟨fm,hfm⟩ := hr.family_present (I.familyOf a)
        dsimp only [a] at hfm
        simp only [hfm,Comp.bind_val',Comp.emitN_val,KeyEntry.compWithTopMin_val]
        obtain ⟨cuts,ghost,hstruct,hghost⟩ := hs a localSt hslot
        have hs' := (decreaseLeaf_spec hstruct (I.native v hv) (value : WithTop ℝ)).1
        have hu' : ∀ X, localSt'.status X = .unopened := by
          intro X
          rw [decreaseLeaf_status_eq]
          exact hu a hreg localSt hslot X
        have hclean' : CleanBefore localSt' (I.localRoot a) (clock a) :=
          decreaseLeaf_cleanBefore hstruct (I.localRoot a) (clock a) (hclean a localSt hslot)
            (I.native v hv) value (htime hv)
        have hmin := ownerLocal_minimum_ge D cert hmst I a localSt' cuts hs' (clock a)
          (ownerUnopened_all_tent_ge D cert hmst I a localSt' (clock a) hu' hclean')
        exact ownerFamilyKeyClean_key_update D cert hmst I clock st hc a _
          (fun _ => le_min (hc a hreg) hmin)
      · exact hc
  · exact hc

theorem ownerFamilyKeysFeasible_nonnegative (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerFamilyKeysFeasible D cert hmst I st) :
    ∀ f p, (0 : WithTop ℝ) ≤ st.familyKeys f p := by
  intro f p
  cases he : st.familyKeys f p with
  | top => exact le_top
  | coe d =>
    obtain ⟨v,hv,hd⟩ := hf f p d he
    exact WithTop.coe_le_coe.mpr ((J_aux_nonneg D cert v).trans hd)

theorem ownerInitialize_familyKeyClean (I : OwnerSchedulerIndex D cert hmst) :
    OwnerFamilyKeyClean D cert hmst I (fun _ => 0) (ownerInitialize D cert hmst I).val := by
  intro a ha
  exact ownerFamilyKeysFeasible_nonnegative D cert hmst I _
    (ownerInitialize_familyKeysFeasible D cert hmst I) _ _
end SSSP.Auxiliary
