import SSSP.Auxiliary.OwnerFamilyPieces
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def familyFirstSplit {n : ℕ} {hn : 1 ≤ n}
    (sfm : splitFindminSFM.State n hn) (lo : ℕ) (pos : Fin n) :=
  if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm
noncomputable def familySecondSplit {n : ℕ} {hn : 1 ≤ n}
    (sfm : splitFindminSFM.State n hn) (hi : ℕ) (pos : Fin n) :=
  if h : pos.val < hi ∧ pos.val+1 < n then splitFindminSFM.split sfm ⟨pos.val+1,h.2⟩ else Comp.pure sfm

/-- Both real family splits are paid by their actual residual SFM resource.
The interval proof supplies the required fresh interior cuts. -/
theorem family_run_splits_amortized {n : ℕ} {hn : 1 ≤ n}
    (sfm : splitFindminSFM.State n hn) (keys : Fin n → WithTop ℝ) (cuts : Finset ℕ)
    (hc : ValidCuts n cuts) (hs : splitFindminSFM.Valid sfm keys cuts)
    (lo hi : ℕ) (pos : Fin n) (hl : lo ≤ pos.val) (hr : pos.val ≤ hi)
    (hex : FamilyPieceValid cuts (.unreg lo hi : EvalPiece n)) :
    let s1 := familyFirstSplit sfm lo pos
    let s2 := familySecondSplit s1.val hi pos
    ValidCuts n (familySplitCuts cuts lo hi pos.val) ∧
    splitFindminSFM.Valid s2.val keys (familySplitCuts cuts lo hi pos.val) ∧
    s1.cost + s2.cost + splitFindminSFM.remCost s2.val ≤ splitFindminSFM.remCost sfm := by
  let c1 := if lo < pos.val then insert pos.val cuts else cuts
  let s1 := familyFirstSplit sfm lo pos
  have hh : hi < n := by have h := hex.bounds; simpa only [familyPieceHi] using h.2
  have hfresh := family_run_fresh hex pos hl hr
  have hs1 : ValidCuts n c1 ∧ splitFindminSFM.Valid s1.val keys c1 ∧
      s1.cost + splitFindminSFM.remCost s1.val ≤ splitFindminSFM.remCost sfm := by
    by_cases hp : lo < pos.val
    · simp only [s1,c1,familyFirstSplit,if_pos hp]
      exact ⟨validCuts_insert hc (by omega) pos.isLt,
        splitFindminSFM.split_valid sfm keys cuts pos hc hs (by omega) (hfresh.1 hp),
        splitFindminSFM.split_cost sfm keys cuts pos hc hs (by omega) (hfresh.1 hp)⟩
    · simpa only [s1,c1,familyFirstSplit,if_neg hp,Comp.pure_cost,Comp.pure_val,zero_add] using
        (show ValidCuts n cuts ∧ splitFindminSFM.Valid sfm keys cuts ∧ splitFindminSFM.remCost sfm ≤ splitFindminSFM.remCost sfm from ⟨hc,hs,le_refl _⟩)
  by_cases hp : pos.val < hi
  · have hpN : pos.val+1 < n := by omega
    have hcond : pos.val < hi ∧ pos.val+1 < n := ⟨hp,hpN⟩
    have hnot : pos.val+1 ∉ c1 := by
      by_cases hp1 : lo < pos.val
      · simpa only [c1,if_pos hp1] using hfresh.2 hp
      · intro h
        apply hfresh.2 hp
        exact Finset.mem_insert_of_mem (by simpa only [c1,if_neg hp1] using h)
    have hc2 := validCuts_insert hs1.1 (by omega : 0 < pos.val+1) hpN
    have hv2 := splitFindminSFM.split_valid s1.val keys c1 ⟨pos.val+1,hpN⟩ hs1.1 hs1.2.1 (by omega : 0 < pos.val+1) hnot
    have hcost2 := splitFindminSFM.split_cost s1.val keys c1 ⟨pos.val+1,hpN⟩ hs1.1 hs1.2.1 (by omega : 0 < pos.val+1) hnot
    have heqc : familySplitCuts cuts lo hi pos.val = insert (pos.val+1) c1 := by
      simp only [familySplitCuts,if_pos hp]; rfl
    simp only [familySecondSplit,dif_pos hcond]
    rw [heqc]
    exact ⟨hc2,hv2,by
      have hh := hs1.2.2
      dsimp only [s1] at hh hcost2
      omega⟩
  · have hno : ¬ (pos.val < hi ∧ pos.val+1 < n) := fun h => hp h.1
    have heqc : familySplitCuts cuts lo hi pos.val = c1 := by
      simp only [familySplitCuts,if_neg hp]; rfl
    simp only [familySecondSplit,dif_neg hno,Comp.pure_cost,Comp.pure_val,add_zero]
    rw [heqc]
    exact ⟨hs1.1,hs1.2.1,hs1.2.2⟩
end SSSP.Auxiliary
