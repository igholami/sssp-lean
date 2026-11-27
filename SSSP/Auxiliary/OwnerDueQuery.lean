import SSSP.Auxiliary.OwnerFamilyNoDue
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- A genuinely due query in an exact unregistered interval selects a position
in that run, returns its stored finite key, and lies inside the actual cell. -/
theorem ownerFamily_due_query (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (lo hi : ℕ) (hlo : lo < I.familySize f)
    (st : OwnerSchedulerState D cert hmst I) (cuts : Finset ℕ)
    (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hs : splitFindminSFM.Valid sfm (st.familyKeys f) cuts) (hc : ValidCuts (I.familySize f) cuts)
    (hp : FamilyPieceValid cuts (.unreg lo hi : EvalPiece (I.familySize f)))
    (z : ℝ)
    (hdue : (checkDue left right ⊤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key).val = some z) :
    let key := (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val
    lo ≤ key.idx.val ∧ key.idx.val ≤ hi ∧ st.familyKeys f key.idx = (z : WithTop ℝ) ∧
      left ≤ z ∧ z < right := by
  change ExactInterval (I.familySize f) cuts lo (hi+1) at hp
  have hfm := (splitFindminSFM.findMin_spec sfm (st.familyKeys f) cuts ⟨lo,hlo⟩ hc hs).1
  have heq : (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val =
      rangeMin (st.familyKeys f) lo (hi+1) hp.1 hp.2.1 :=
    hfm.trans (specFindMin_of_exactInterval hp ⟨lo,hlo⟩ rfl)
  have hspec := rangeMin_key_spec (st.familyKeys f) hp.1 hp.2.1
  rw [← heq] at hspec
  have hcheck := ((checkDue_spec left right ⊤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key).1 z).mp hdue
  exact ⟨hspec.2.1.1,by have := hspec.2.1.2; omega,
    hspec.2.2.symm.trans hcheck.1,hcheck.2.1,hcheck.2.2.1⟩
end SSSP.Auxiliary
