import SSSP.Auxiliary.OwnerRegistrationLeases
import SSSP.Auxiliary.OwnerLeasePotential
import SSSP.Auxiliary.OwnerRunQueryCalendar
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- One real stored boundary key witnesses a persistent run lease. It need
not be the minimizing entry, and subsequent decreases preserve the witness. -/
def OwnerRunLease (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F) (lo hi : ℕ) (upper : ℝ) : Prop :=
  ∃ p : Fin (I.familySize f), lo ≤ p.val ∧ p.val ≤ hi ∧ st.familyKeys f p ≤ (upper : WithTop ℝ)

theorem OwnerRunLease.mono (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} {f : Fin I.F} {lo hi : ℕ} {upper : ℝ}
    (h : OwnerRunLease D cert hmst I st f lo hi upper) (hk : st'.familyKeys ≤ st.familyKeys) :
    OwnerRunLease D cert hmst I st' f lo hi upper := by
  obtain ⟨p,hlo,hhi,hu⟩ := h
  exact ⟨p,hlo,hhi,(hk f p).trans hu⟩

theorem ownerRunLease_query_upper (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F) (lo hi : ℕ) (upper : ℝ)
    (cuts : Finset ℕ) (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hc : ValidCuts (I.familySize f) cuts) (hs : splitFindminSFM.Valid sfm (st.familyKeys f) cuts)
    (hex : FamilyPieceValid cuts (.unreg lo hi : EvalPiece (I.familySize f)))
    (hlo : lo < I.familySize f) (hu : OwnerRunLease D cert hmst I st f lo hi upper) :
    (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key ≤ (upper : WithTop ℝ) := by
  change ExactInterval (I.familySize f) cuts lo (hi+1) at hex
  obtain ⟨p,hl,hh,hkey⟩ := hu
  have hf := (splitFindminSFM.findMin_spec sfm (st.familyKeys f) cuts ⟨lo,hlo⟩ hc hs).1
  have he := specFindMin_of_exactInterval (keys := st.familyKeys f) hex ⟨lo,hlo⟩ rfl
  rw [hf,he]
  exact ((rangeMin_key_spec (st.familyKeys f) hex.1 hex.2.1).1 p hl (by omega)).trans hkey

/-- The actual unsuccessful SFM query pays one calendar unit from its run's
finite stored-key witness. -/
theorem ownerRunLease_failed_query_pays (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F) (lo hi : ℕ) (upper left right : ℝ)
    (cuts : Finset ℕ) (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hc : ValidCuts (I.familySize f) cuts) (hs : splitFindminSFM.Valid sfm (st.familyKeys f) cuts)
    (hex : FamilyPieceValid cuts (.unreg lo hi : EvalPiece (I.familySize f)))
    (hlo : lo < I.familySize f) (hu : OwnerRunLease D cert hmst I st f lo hi upper)
    (hfront : ∀ p : Fin (I.familySize f), lo ≤ p.val → p.val ≤ hi →
      (left : WithTop ℝ) ≤ st.familyKeys f p)
    (hw : right = left + I.width f)
    (hfailed : (checkDue left right ⊤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key).val = none) :
    1 + ownerCalendarLease (I.width f) right upper ≤ ownerCalendarLease (I.width f) left upper := by
  change ExactInterval (I.familySize f) cuts lo (hi+1) at hex
  have hf := (splitFindminSFM.findMin_spec sfm (st.familyKeys f) cuts ⟨lo,hlo⟩ hc hs).1
  have he := specFindMin_of_exactInterval (keys := st.familyKeys f) hex ⟨lo,hlo⟩ rfl
  have hlower : (left : WithTop ℝ) ≤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key := by
    rw [hf,he]
    have hm := rangeMin_key_spec (st.familyKeys f) hex.1 hex.2.1
    rw [hm.2.2]
    exact hfront _ hm.2.1.1 (by have := hm.2.1.2; omega)
  have hupper := ownerRunLease_query_upper D cert hmst I st f lo hi upper cuts sfm hc hs hex hlo hu
  exact ownerCalendarLease_advance (I.width f) left right upper (I.width_pos f) hw
    (owner_failed_query_lease left right upper _ hlower hupper hfailed)

/-- Actual registration installs lease witnesses for precisely its surviving
left and right unregistered runs, using the actual final stored keys. -/
theorem ownerRegisterAtom_run_leases (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hready : OwnerStorageReady D cert hmst I st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hlo : lo ≤ pos.val) (hhi : pos.val ≤ hi) (hn : hi < I.familySize f)
    (hbits : ∀ p : Fin (I.familySize f), lo ≤ p.val → p.val ≤ hi →
      st.registered (I.familyOrder f p) = false) :
    let out := (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2
    (lo < pos.val → OwnerRunLease D cert hmst I out f lo (pos.val-1)
      (max right (z + I.diameter (I.familyOrder f pos) + I.gap f (pos.val-1)))) ∧
    (pos.val < hi → OwnerRunLease D cert hmst I out f (pos.val+1) hi
      (max right (z + I.diameter (I.familyOrder f pos) + I.gap f pos.val))) := by
  have hh := ownerRegisterAtom_boundary_keys D cert hmst I f right z lo hi pos st hready hstruct hu
  constructor
  · intro hl
    let p : Fin (I.familySize f) := ⟨pos.val-1,by omega⟩
    refine ⟨p,by dsimp [p]; omega,le_refl _,?_⟩
    exact hh.1 hl (hbits p (by dsimp [p]; omega) (by dsimp [p]; omega))
  · intro hr
    let p : Fin (I.familySize f) := ⟨pos.val+1,by omega⟩
    refine ⟨p,le_refl _,by dsimp [p]; omega,?_⟩
    exact hh.2 ⟨hr,by omega⟩ (hbits p (by dsimp [p]; omega) (by dsimp [p]; omega))

end SSSP.Auxiliary
