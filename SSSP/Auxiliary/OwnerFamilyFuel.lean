import SSSP.Auxiliary.OwnerFamilyPieces
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Evaluation

def familyPieceWidth {n : ℕ} (p : EvalPiece n) : ℕ := familyPieceHi p + 1 - familyPieceLo p
def familyPieceWork {n : ℕ} : EvalPiece n → ℕ
  | .reg _ => 1
  | .unreg lo hi => 3 * (hi + 1 - lo) + 1
def familyCursorWork {n : ℕ} (ps : List (EvalPiece n)) : ℕ := (ps.map familyPieceWork).sum

theorem familyPieceWork_pos {n : ℕ} (p : EvalPiece n) : 0 < familyPieceWork p := by
  cases p <;> simp only [familyPieceWork] <;> omega

theorem familyCursorWork_append {n : ℕ} (xs ys : List (EvalPiece n)) :
    familyCursorWork (xs ++ ys) = familyCursorWork xs + familyCursorWork ys := by
  simp [familyCursorWork,List.map_append,List.sum_append]

theorem familySplitPieces_work {n : ℕ} (lo hi : ℕ) (pos : Fin n)
    (hl : lo ≤ pos.val) (hr : pos.val ≤ hi) :
    familyCursorWork (familySplitPieces lo hi pos) < familyPieceWork (.unreg lo hi : EvalPiece n) := by
  by_cases h1 : lo < pos.val <;> by_cases h2 : pos.val < hi <;>
    simp only [familySplitPieces,h1,h2,↓reduceIte,familyCursorWork,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,familyPieceWork] <;> omega

private theorem family_width_sum_le {n : ℕ} (ps : List (EvalPiece n)) (lower upper : ℕ)
    (horder : ps.Pairwise (fun p q => familyPieceHi p < familyPieceLo q))
    (hbound : ∀ p ∈ ps, lower ≤ familyPieceLo p ∧ familyPieceLo p ≤ familyPieceHi p ∧ familyPieceHi p < upper) :
    (ps.map familyPieceWidth).sum ≤ upper - lower := by
  induction ps generalizing lower with
  | nil => simp
  | cons p rest ih =>
    have hp := hbound p (List.mem_cons_self ..)
    have ho := List.pairwise_cons.mp horder
    have hrest := ih (familyPieceHi p + 1) ho.2 (by
      intro q hq
      have hb := hbound q (List.mem_cons_of_mem _ hq)
      have hlt := ho.1 q hq
      exact ⟨by omega,hb.2⟩)
    simp only [List.map_cons,List.sum_cons,familyPieceWidth]
    omega

theorem FamilyPiecesValid.cursorWork_le {n : ℕ} {cuts : Finset ℕ} {ps : List (EvalPiece n)}
    (h : FamilyPiecesValid cuts ps) : familyCursorWork ps ≤ 4 * n := by
  have hs := family_width_sum_le ps 0 n h.ordered (by
    intro p hp
    have hb := (h.wf p hp).bounds
    exact ⟨Nat.zero_le _,hb⟩)
  have hw : ∀ p ∈ ps, familyPieceWork p ≤ 4 * familyPieceWidth p := by
    intro p hp
    have hb := (h.wf p hp).bounds
    cases p with
    | reg p => simp [familyPieceWork,familyPieceWidth,familyPieceLo,familyPieceHi]
    | unreg lo hi =>
      simp only [familyPieceWork,familyPieceWidth,familyPieceLo,familyPieceHi] at hb ⊢
      omega
  have hsum : (ps.map familyPieceWork).sum ≤ 4 * (ps.map familyPieceWidth).sum := by
    clear h hs
    induction ps with
    | nil => simp
    | cons p rest ih =>
      have hp := hw p (List.mem_cons_self ..)
      have hr := ih (by intro p hp; exact hw p (List.mem_cons_of_mem _ hp))
      simp only [List.map_cons,List.sum_cons]
      omega
  exact hsum.trans (Nat.mul_le_mul_left 4 (by simpa using hs))

theorem familyCursorWork_eq_zero_iff {n : ℕ} (ps : List (EvalPiece n)) :
    familyCursorWork ps = 0 ↔ ps = [] := by
  cases ps with
  | nil => simp [familyCursorWork]
  | cons p rest =>
    have hp := familyPieceWork_pos p
    simp only [familyCursorWork,List.map_cons,List.sum_cons]
    constructor
    · intro h; omega
    · intro h; cases h

theorem familyCursorWork_cons {n : ℕ} (p : EvalPiece n) (ps : List (EvalPiece n)) :
    familyCursorWork (p :: ps) = familyPieceWork p + familyCursorWork ps := rfl
end SSSP.Auxiliary
