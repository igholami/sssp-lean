import SSSP.Auxiliary.OwnerFamilyPieces
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Evaluation

def FamilyPieceCovers {n : ℕ} (p : EvalPiece n) (i : Fin n) : Prop :=
  familyPieceLo p ≤ i.val ∧ i.val ≤ familyPieceHi p

theorem familySplitPieces_covers_iff {n : ℕ} (lo hi : ℕ) (pos i : Fin n)
    (hlo : lo ≤ pos.val) (hhi : pos.val ≤ hi) :
    (∃ p ∈ familySplitPieces lo hi pos, FamilyPieceCovers p i) ↔
      FamilyPieceCovers (.unreg lo hi : EvalPiece n) i := by
  by_cases hl : lo < pos.val <;> by_cases hr : pos.val < hi <;>
    simp [familySplitPieces,FamilyPieceCovers,familyPieceLo,familyPieceHi,hl,hr] <;> omega

end SSSP.Auxiliary
