import SSSP.Evaluation.SlotInvariants
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

def familyPieceLo {n : ℕ} : EvalPiece n → ℕ
  | .reg p => p.val
  | .unreg lo _ => lo
def familyPieceHi {n : ℕ} : EvalPiece n → ℕ
  | .reg p => p.val
  | .unreg _ hi => hi

def FamilyPieceValid {n : ℕ} (cuts : Finset ℕ) (p : EvalPiece n) : Prop :=
  ExactInterval n cuts (familyPieceLo p) (familyPieceHi p + 1)

structure FamilyPiecesValid {n : ℕ} (cuts : Finset ℕ) (pieces : List (EvalPiece n)) : Prop where
  wf : ∀ p ∈ pieces, FamilyPieceValid cuts p
  ordered : pieces.Pairwise (fun p q => familyPieceHi p < familyPieceLo q)

 theorem FamilyPiecesValid.sublist {n : ℕ} {cuts : Finset ℕ}
    {xs ys : List (EvalPiece n)} (h : FamilyPiecesValid cuts ys) (hs : xs.Sublist ys) :
    FamilyPiecesValid cuts xs :=
  ⟨fun p hp => h.wf p (hs.subset hp), h.ordered.sublist hs⟩

 theorem FamilyPieceValid.bounds {n : ℕ} {cuts : Finset ℕ} {p : EvalPiece n}
    (h : FamilyPieceValid cuts p) : familyPieceLo p ≤ familyPieceHi p ∧ familyPieceHi p < n := by
  obtain ⟨hl,hh,_,_,_⟩ := h
  omega

 theorem family_run_fresh {n : ℕ} {cuts : Finset ℕ} {lo hi : ℕ}
    (h : FamilyPieceValid cuts (.unreg lo hi : EvalPiece n))
    (pos : Fin n) (hlo : lo ≤ pos.val) (hhi : pos.val ≤ hi) :
    (lo < pos.val → pos.val ∉ cuts) ∧
      (pos.val < hi → pos.val + 1 ∉ insert pos.val cuts) := by
  change ExactInterval n cuts lo (hi + 1) at h
  constructor
  · intro hl hm
    exact h.2.2.2.2 _ hm ⟨hl,by omega⟩
  · intro hh hm
    rcases Finset.mem_insert.mp hm with he | hm
    · omega
    · exact h.2.2.2.2 _ hm ⟨by omega,by omega⟩

 theorem FamilyPieceValid.insert_disjoint {n : ℕ} {cuts : Finset ℕ} {p : EvalPiece n} {c : ℕ}
    (h : FamilyPieceValid cuts p) (hc : c ≤ familyPieceLo p ∨ familyPieceHi p + 1 ≤ c) :
    FamilyPieceValid (insert c cuts) p := exactInterval_insert_disjoint h hc

 theorem FamilyPiecesValid.append {n : ℕ} {cuts : Finset ℕ} {xs ys : List (EvalPiece n)}
    (hx : FamilyPiecesValid cuts xs) (hy : FamilyPiecesValid cuts ys)
    (hxy : ∀ x ∈ xs, ∀ y ∈ ys, familyPieceHi x < familyPieceLo y) :
    FamilyPiecesValid cuts (xs ++ ys) := by
  refine ⟨?_, List.pairwise_append.mpr ⟨hx.ordered,hy.ordered,hxy⟩⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hx.wf p hp
  · exact hy.wf p hp


def familySplitCuts (cuts : Finset ℕ) (lo hi pos : ℕ) : Finset ℕ :=
  let cuts1 := if lo < pos then insert pos cuts else cuts
  if pos < hi then insert (pos + 1) cuts1 else cuts1

def familySplitPieces {n : ℕ} (lo hi : ℕ) (pos : Fin n) : List (EvalPiece n) :=
  (if lo < pos.val then [.unreg lo (pos.val - 1)] else []) ++ [.reg pos] ++
    (if pos.val < hi then [.unreg (pos.val + 1) hi] else [])

 theorem familySplitPieces_bounds {n : ℕ} {lo hi : ℕ} {pos : Fin n}
    (hl : lo ≤ pos.val) (hr : pos.val ≤ hi) :
    ∀ p ∈ familySplitPieces lo hi pos,
      lo ≤ familyPieceLo p ∧ familyPieceHi p ≤ hi := by
  intro p hp
  by_cases h1 : lo < pos.val <;> by_cases h2 : pos.val < hi <;>
    simp only [familySplitPieces, h1, h2, ↓reduceIte, List.nil_append, List.cons_append,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl <;> simp only [familyPieceLo, familyPieceHi] <;> omega

 theorem familySplitPieces_valid {n : ℕ} {cuts : Finset ℕ} {lo hi : ℕ}
    (hex : FamilyPieceValid cuts (.unreg lo hi : EvalPiece n))
    (pos : Fin n) (hl : lo ≤ pos.val) (hr : pos.val ≤ hi) :
    FamilyPiecesValid (familySplitCuts cuts lo hi pos.val) (familySplitPieces lo hi pos) := by
  have hlohi : lo ≤ hi := by have := hex.bounds; simpa only [familyPieceLo,familyPieceHi] using this.1
  have hh : hi < n := by have := hex.bounds; simpa only [familyPieceLo,familyPieceHi] using this.2
  change ExactInterval n cuts lo (hi+1) at hex
  by_cases h1 : lo < pos.val
  · have hs1 := exactInterval_split hex h1 (by omega : pos.val < hi+1)
    have hpos : 0 < pos.val := by omega
    by_cases h2 : pos.val < hi
    · have hs2 := exactInterval_split hs1.2.2.2.2 (by omega : pos.val < pos.val+1) (by omega : pos.val+1 < hi+1)
      have hleft := exactInterval_insert_disjoint hs1.2.2.2.1 (Or.inr (by omega : pos.val ≤ pos.val+1))
      constructor
      · intro p hp
        simp only [familySplitPieces,h1,h2,↓reduceIte,List.cons_append,List.nil_append,
          List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl
        · simpa only [FamilyPieceValid,familyPieceLo,familyPieceHi,familySplitCuts,h1,h2,↓reduceIte,
            Nat.sub_add_cancel (by omega : 1 ≤ pos.val)] using hleft
        · simpa [FamilyPieceValid,familyPieceLo,familyPieceHi,familySplitCuts,h1,h2] using hs2.2.2.2.1
        · simpa [FamilyPieceValid,familyPieceLo,familyPieceHi,familySplitCuts,h1,h2] using hs2.2.2.2.2
      · simp [familySplitPieces,h1,h2,List.pairwise_cons,familyPieceLo,familyPieceHi] <;> omega
    · have heq : pos.val = hi := by omega
      constructor
      · intro p hp
        simp only [familySplitPieces,h1,h2,↓reduceIte,List.cons_append,List.nil_append,List.append_nil,
          List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl
        · simpa only [FamilyPieceValid,familyPieceLo,familyPieceHi,familySplitCuts,h1,h2,↓reduceIte,
            Nat.sub_add_cancel (by omega : 1 ≤ pos.val)] using hs1.2.2.2.1
        · simp only [FamilyPieceValid,familyPieceLo,familyPieceHi,familySplitCuts,h1,h2,↓reduceIte]
          simpa only [heq] using hs1.2.2.2.2
      · simp [familySplitPieces,h1,h2,List.pairwise_cons,familyPieceLo,familyPieceHi] <;> omega
  · have heq : lo = pos.val := by omega
    by_cases h2 : pos.val < hi
    · have hs2 := exactInterval_split hex (by omega : lo < pos.val+1) (by omega : pos.val+1 < hi+1)
      constructor
      · intro p hp
        simp only [familySplitPieces,h1,h2,↓reduceIte,List.cons_append,List.nil_append,
          List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl
        · simp only [FamilyPieceValid,familyPieceLo,familyPieceHi,familySplitCuts,h1,h2,↓reduceIte]
          simpa only [heq] using hs2.2.2.2.1
        · simpa [FamilyPieceValid,familyPieceLo,familyPieceHi,familySplitCuts,h1,h2] using hs2.2.2.2.2
      · simp [familySplitPieces,h1,h2,List.pairwise_cons,familyPieceLo,familyPieceHi] <;> omega
    · have heq2 : hi = pos.val := by omega
      constructor
      · intro p hp
        simp only [familySplitPieces,h1,h2,↓reduceIte,List.nil_append,List.append_nil,List.mem_singleton] at hp
        subst p
        simp only [FamilyPieceValid,familyPieceLo,familyPieceHi,familySplitCuts,h1,h2,↓reduceIte]
        simpa only [heq,heq2] using hex
      · simp [familySplitPieces,h1,h2]


 theorem FamilyPieceValid.familySplit_disjoint {n : ℕ} {cuts : Finset ℕ}
    {p : EvalPiece n} {lo hi pos : ℕ} (h : FamilyPieceValid cuts p)
    (hl : lo ≤ pos) (hr : pos ≤ hi)
    (hd : familyPieceHi p < lo ∨ hi < familyPieceLo p) :
    FamilyPieceValid (familySplitCuts cuts lo hi pos) p := by
  have h1 : pos ≤ familyPieceLo p ∨ familyPieceHi p + 1 ≤ pos := by rcases hd with h | h <;> omega
  have h2 : pos+1 ≤ familyPieceLo p ∨ familyPieceHi p + 1 ≤ pos+1 := by rcases hd with h | h <;> omega
  by_cases ha : lo < pos <;> by_cases hb : pos < hi
  · simpa only [familySplitCuts,ha,hb,↓reduceIte] using (h.insert_disjoint h1).insert_disjoint h2
  · simpa only [familySplitCuts,ha,hb,↓reduceIte] using h.insert_disjoint h1
  · simpa only [familySplitCuts,ha,hb,↓reduceIte] using h.insert_disjoint h2
  · simpa only [familySplitCuts,ha,hb,↓reduceIte] using h

 theorem FamilyPiecesValid.split_run {n : ℕ} {cuts : Finset ℕ}
    {pre rest : List (EvalPiece n)} {lo hi : ℕ}
    (h : FamilyPiecesValid cuts (pre ++ .unreg lo hi :: rest))
    (pos : Fin n) (hl : lo ≤ pos.val) (hr : pos.val ≤ hi) :
    FamilyPiecesValid (familySplitCuts cuts lo hi pos.val)
      (pre ++ familySplitPieces lo hi pos ++ rest) := by
  have hh := h.wf (.unreg lo hi) (List.mem_append_right pre (List.mem_cons_self ..))
  have ho := List.pairwise_append.mp h.ordered
  have ho2 := List.pairwise_cons.mp ho.2.1
  have hpre : ∀ p ∈ pre, familyPieceHi p < lo := by
    intro p hp
    exact ho.2.2 p hp _ (List.mem_cons_self ..)
  have hrest : ∀ p ∈ rest, hi < familyPieceLo p := ho2.1
  have hp : FamilyPiecesValid (familySplitCuts cuts lo hi pos.val) pre := by
    refine ⟨?_,ho.1⟩
    intro p hm
    exact (h.wf p (List.mem_append_left _ hm)).familySplit_disjoint hl hr (Or.inl (hpre p hm))
  have ht : FamilyPiecesValid (familySplitCuts cuts lo hi pos.val) rest := by
    refine ⟨?_,ho2.2⟩
    intro p hm
    exact (h.wf p (List.mem_append_right _ (List.mem_cons_of_mem _ hm))).familySplit_disjoint hl hr (Or.inr (hrest p hm))
  have hs := familySplitPieces_valid hh pos hl hr
  have hb := familySplitPieces_bounds hl hr
  apply FamilyPiecesValid.append (FamilyPiecesValid.append hp hs ?_) ht ?_
  · intro p hpm q hqm
    have hq := hb q hqm
    have hp := hpre p hpm
    omega
  · intro p hpm q hqm
    rcases List.mem_append.mp hpm with hpm | hpm
    · exact ho.2.2 p hpm q (List.mem_cons_of_mem _ hqm)
    · have hp := hb p hpm
      have hq := hrest q hqm
      omega

end SSSP.Auxiliary
