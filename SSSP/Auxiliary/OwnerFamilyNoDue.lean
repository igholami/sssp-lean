import SSSP.Auxiliary.OwnerCellProtected
import SSSP.Auxiliary.OwnerBaseOffers
import SSSP.Auxiliary.OwnerFamilyStructural
import SSSP.Auxiliary.OwnerFamilyKeyClean
import SSSP.Evaluation.ProtectedOpening
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

private theorem checkDue_none_above (u v : ℝ) (key : WithTop ℝ)
    (hlower : (u : WithTop ℝ) ≤ key) (hn : (checkDue u v ⊤ key).val = none) : (v : WithTop ℝ) ≤ key := by
  cases hk : key with
  | top => exact le_top
  | coe z =>
    rw [hk] at hlower
    by_contra hv
    have hlt : z < v := WithTop.coe_lt_coe.mp (lt_of_not_ge hv)
    have he := ((checkDue_spec u v ⊤ key).1 z).mpr
      ⟨hk,WithTop.coe_le_coe.mp hlower,hlt,le_top⟩
    rw [hn] at he
    cases he

/-- An actual unregistered-run query which is not due certifies every stored
family key in that exact run is at or beyond the current cell end. -/
theorem ownerFamily_no_due_keys (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (u v : ℝ) (lo hi : ℕ) (hlo : lo < I.familySize f)
    (st : OwnerSchedulerState D cert hmst I) (cuts : Finset ℕ)
    (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hs : splitFindminSFM.Valid sfm (st.familyKeys f) cuts) (hc : ValidCuts (I.familySize f) cuts)
    (hp : FamilyPieceValid cuts (.unreg lo hi : EvalPiece (I.familySize f)))
    (hkeys : ∀ i : Fin (I.familySize f), lo ≤ i.val → i.val ≤ hi → (u : WithTop ℝ) ≤ st.familyKeys f i)
    (hn : (checkDue u v ⊤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key).val = none) :
    ∀ i : Fin (I.familySize f), lo ≤ i.val → i.val ≤ hi → (v : WithTop ℝ) ≤ st.familyKeys f i := by
  change ExactInterval (I.familySize f) cuts lo (hi+1) at hp
  have hfm := (splitFindminSFM.findMin_spec sfm (st.familyKeys f) cuts ⟨lo,hlo⟩ hc hs).1
  have heq : (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val =
      rangeMin (st.familyKeys f) lo (hi+1) hp.1 hp.2.1 :=
    hfm.trans (specFindMin_of_exactInterval hp ⟨lo,hlo⟩ rfl)
  have hspec := rangeMin_key_spec (st.familyKeys f) hp.1 hp.2.1
  rw [← heq] at hspec
  have hlower : (u : WithTop ℝ) ≤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key := by
    rw [hspec.2.2]
    exact hkeys _ hspec.2.1.1 (by have := hspec.2.1.2; omega)
  have habove := checkDue_none_above u v _ hlower hn
  intro i hil hih
  exact habove.trans (hspec.1 i hil (by omega))

/-- A skipped genuine family run has no outstanding protected target due in the
cell: an available exact local suffix would force a smaller due family minimum. -/
theorem ownerFamily_no_due_protected (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hcanonical : OwnerCanonicalActivation D cert hmst I m cell)
    (hbefore : OwnerExactBeforeMarker D cert hmst I st m)
    (hexit : OwnerExternalRelaxed D cert hmst I st) (hbase : OwnerBaseOffersPosted D cert hmst I st)
    (hlower : OwnerPendingLower D cert hmst I st) (lo hi : ℕ)
    (hkeys : ∀ i : Fin (I.familySize cell.family), lo ≤ i.val → i.val ≤ hi →
      (cell.right : WithTop ℝ) ≤ st.familyKeys cell.family i)
    (i : Fin (I.familySize cell.family)) (hil : lo ≤ i.val) (hih : i.val ≤ hi)
    (s : OwnerLocalState D cert hmst I (I.familyOrder cell.family i))
    (hslot : st.localState (I.familyOrder cell.family i) = some s)
    (hunreg : st.registered (I.familyOrder cell.family i) = false)
    (cuts : Finset ℕ) (hs : StructInv (I.bundle (I.familyOrder cell.family i)).onh cuts s (fun _ => False))
    (hf : FeasInv (I.bundle (I.familyOrder cell.family i)).onh [(auxRoot D cert,0)] s)
    (hlife : ProtectedLifecycle (ownerIdealSeeded D cert hmst I (I.familyOrder cell.family i))
      (I.bundle (I.familyOrder cell.family i)).onh s) :
    ProtectedBefore (ownerIdealSeeded D cert hmst I (I.familyOrder cell.family i))
      (I.bundle (I.familyOrder cell.family i)).onh s (I.localRoot (I.familyOrder cell.family i)) cell.right := by
  intro y hy hanc hdue
  by_cases hem : s.emitted y = ⊤
  · obtain ⟨A⟩ := ownerRoot_availableSuffix D cert hmst I st m cell hcanonical hbefore hexit hbase.1 hbase.2
      (I.familyOrder cell.family i) (I.familyOf_order cell.family i) s hslot cuts hs hf hlife y hy hdue hem
    have hsmall : s.tent A.entry ≤ targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
        ((I.bundle (I.familyOrder cell.family i)).cap.D.proj y) := by
      rw [A.ready]
      exact A.entry_time_le
    have hkey := hlower (I.familyOrder cell.family i) hunreg s hslot A.entry
    rw [ownerFamily_key_order] at hkey
    have hbig := (hkeys i hil hih).trans (hkey.trans hsmall)
    exact False.elim (not_lt_of_ge hbig hdue)
  · exact hlife.emitted_exact y hy hem

end SSSP.Auxiliary
