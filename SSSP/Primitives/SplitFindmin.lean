import SSSP.Model.CostModel
import SSSP.Model.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Interval Minima Under Splits and Decreases (Section 3.5)

Formalizes:
- Lexicographically ordered `(key : WithTop ℝ, idx : Fin k)` records and exact
  mathematical interval-minimum specification `specFindMin`.
- Composable split--findmin interface `SFMFamily` with explicit remaining-budget
  amortized cost accounting.
- Lemma 3.10 (`lem:dyadic-minima`): dyadic balanced binary tree representation
  with `O(k (1 + log k))` aggregate init + splits and `O(1)` worst-case
  decrease, `findMin`, and descriptor lookup.
- Lemma 3.11 (`lem:sequences`): generic one-level blocking functor `blockedSFM`,
  applied once (`O(k (1 + log log (k + 4)))`) and a second time (`O(k τ(k))`),
  yielding exact correctness and total cost `O(q + q' + k τ(k))` for arbitrary
  valid sequences of splits, `q` decreases, and `q'` queries.
-/

set_option autoImplicit false

namespace SSSP.Primitives

open SSSP.Model

private theorem sfm_bind_emit_val {α β : Type} (op : Op) (v : α) (f : α → Comp β) :
    (Comp.bind (Comp.emit op v) f).val = (f v).val := rfl

private theorem sfm_bind_emit_cost {α β : Type} (op : Op) (v : α) (f : α → Comp β) :
    (Comp.bind (Comp.emit op v) f).cost = 1 + (f v).cost := by
  simp [Comp.bind, Comp.emit, Comp.cost]; omega

/-! ## Section 1: Lexicographically Ordered Key Records -/

/-- A record `(key, idx)` with keys in `WithTop ℝ`, tie-broken by original index. -/
structure KeyEntry (k : ℕ) where
  key : WithTop ℝ
  idx : Fin k

namespace KeyEntry

variable {k : ℕ}

/-- Lexicographic `≤` on `(key, idx)`. -/
def le (a b : KeyEntry k) : Prop :=
  a.key < b.key ∨ (a.key = b.key ∧ a.idx ≤ b.idx)

/-- Lexicographic `<` on `(key, idx)`. -/
def lt (a b : KeyEntry k) : Prop :=
  a.key < b.key ∨ (a.key = b.key ∧ a.idx < b.idx)

noncomputable instance : LinearOrder (KeyEntry k) where
  le := le
  lt := lt
  le_refl a := Or.inr ⟨rfl, le_refl _⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, hi1⟩ <;> rcases hbc with h2 | ⟨h2, hi2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, le_trans hi1 hi2⟩
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨hk, hi⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h' | ⟨hk', _⟩)
        · exact not_lt_of_gt h h'
        · exact ne_of_lt h hk'.symm
      · refine ⟨Or.inr ⟨hk, le_of_lt hi⟩, ?_⟩
        rintro (h' | ⟨_, hi'⟩)
        · rw [hk] at h'; exact lt_irrefl _ h'
        · exact not_le_of_gt hi hi'
    · rintro ⟨h1 | ⟨hk, hi⟩, hnot⟩
      · exact Or.inl h1
      · refine Or.inr ⟨hk, lt_of_le_of_ne hi ?_⟩
        intro heq; apply hnot; exact Or.inr ⟨hk.symm, heq ▸ le_refl _⟩
  le_antisymm a b hab hba := by
    cases a with | mk ka ia =>
    cases b with | mk kb ib =>
    rcases hab with h1 | ⟨hk1, hi1⟩
    · rcases hba with h2 | ⟨hk2, _⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact absurd hk2 (ne_of_gt h1)
    · rcases hba with h2 | ⟨_, hi2⟩
      · exact absurd hk1 (ne_of_gt h2)
      · subst hk1; congr; exact le_antisymm hi1 hi2
  le_total a b := by
    rcases lt_trichotomy a.key b.key with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.idx b.idx with hi | hi
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

theorem le_iff (a b : KeyEntry k) :
    a ≤ b ↔ a.key < b.key ∨ (a.key = b.key ∧ a.idx ≤ b.idx) := Iff.rfl

/-- Traced comparison of two `WithTop ℝ` keys (cost = 2). -/
noncomputable def compWithTopLe (a b : WithTop ℝ) : Comp Bool :=
  Comp.bind (Comp.emit .branch ()) fun _ =>
  Comp.emit .realCompare (@decide (a ≤ b) (Classical.propDecidable _))

theorem compWithTopLe_val (a b : WithTop ℝ) :
    (compWithTopLe a b).val = true ↔ a ≤ b := by
  simp [compWithTopLe]

theorem compWithTopLe_cost (a b : WithTop ℝ) : (compWithTopLe a b).cost = 2 := rfl

/-- Traced minimum of two `WithTop ℝ` keys (cost = 3). -/
noncomputable def compWithTopMin (a b : WithTop ℝ) : Comp (WithTop ℝ) :=
  Comp.bind (compWithTopLe a b) fun cmp =>
    if cmp then Comp.emit .realCopy a else Comp.emit .realCopy b

theorem compWithTopMin_val (a b : WithTop ℝ) : (compWithTopMin a b).val = min a b := by
  unfold compWithTopMin compWithTopLe
  simp only [Comp.bind_val', Comp.emit_val]
  by_cases h : a ≤ b
  · simp [h, min_eq_left h]
  · simp [h, min_eq_right (le_of_not_ge h)]

theorem compWithTopMin_cost (a b : WithTop ℝ) : (compWithTopMin a b).cost = 3 := by
  unfold compWithTopMin compWithTopLe
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  split_ifs <;> rfl

/-- Traced lexicographic comparison of two `KeyEntry k` values (cost = 3). -/
noncomputable def compLe (a b : KeyEntry k) : Comp Bool :=
  Comp.bind (compWithTopLe a.key b.key) fun _ =>
  Comp.emit .wordCmp (@decide (a ≤ b) (Classical.propDecidable _))

theorem compLe_val (a b : KeyEntry k) : (compLe a b).val = true ↔ a ≤ b := by
  simp [compLe]

theorem compLe_cost (a b : KeyEntry k) : (compLe a b).cost = 3 := rfl

/-- Traced lexicographic minimum of two `KeyEntry k` values (cost = 4). -/
noncomputable def compMin (a b : KeyEntry k) : Comp (KeyEntry k) :=
  Comp.bind (compLe a b) fun cmp =>
    if cmp then Comp.emit .realCopy a else Comp.emit .realCopy b

theorem compMin_val (a b : KeyEntry k) : (compMin a b).val = min a b := by
  unfold compMin compLe compWithTopLe
  simp only [Comp.bind_val', Comp.emit_val]
  by_cases h : a ≤ b
  · simp [h, min_eq_left h]
  · simp [h, min_eq_right (le_of_not_ge h)]

theorem compMin_cost (a b : KeyEntry k) : (compMin a b).cost = 4 := by
  unfold compMin compLe compWithTopLe
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  split_ifs <;> rfl

end KeyEntry

/-! ## Section 2: Exact Interval-Minimum Specification -/

/-- A cut set `cuts ⊆ {1, ..., k - 1}` partitioning `[0, k)` into contiguous nonempty intervals. -/
def ValidCuts (k : ℕ) (cuts : Finset ℕ) : Prop :=
  ∀ c ∈ cuts, 0 < c ∧ c < k

theorem validCuts_empty (k : ℕ) : ValidCuts k ∅ := fun _ h => by cases h

theorem validCuts_insert {k : ℕ} {cuts : Finset ℕ} (hc : ValidCuts k cuts)
    {pos : ℕ} (h1 : 0 < pos) (h2 : pos < k) :
    ValidCuts k (insert pos cuts) := by
  intro c hmem
  rcases Finset.mem_insert.mp hmem with rfl | h
  · exact ⟨h1, h2⟩
  · exact hc c h

theorem validCuts_card_le {k : ℕ} {cuts : Finset ℕ} (hc : ValidCuts k cuts) :
    cuts.card ≤ k - 1 := by
  have hsub : cuts ⊆ Finset.Ico 1 k := by
    intro c hmem
    have ⟨h1, h2⟩ := hc c hmem
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  calc cuts.card ≤ (Finset.Ico 1 k).card := Finset.card_le_card hsub
    _ = k - 1 := Nat.card_Ico 1 k

/-- Left endpoint of the live interval containing `i` under `cuts`. -/
def intervalLo (cuts : Finset ℕ) (i : ℕ) : ℕ :=
  ((insert 0 cuts).filter (fun c => c ≤ i)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Nat.zero_le _⟩⟩

/-- Right endpoint (exclusive) of the live interval containing `i < k` under `cuts`. -/
def intervalHi (k : ℕ) (cuts : Finset ℕ) (i : ℕ) (hi : i < k) : ℕ :=
  ((insert k cuts).filter (fun c => i < c)).min'
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hi⟩⟩

theorem intervalLo_le (cuts : Finset ℕ) (i : ℕ) : intervalLo cuts i ≤ i := by
  unfold intervalLo
  exact (Finset.mem_filter.mp (Finset.max'_mem ((insert 0 cuts).filter (fun c => c ≤ i)) _)).2

theorem intervalLo_mem (cuts : Finset ℕ) (i : ℕ) :
    intervalLo cuts i = 0 ∨ intervalLo cuts i ∈ cuts := by
  unfold intervalLo
  exact Finset.mem_insert.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

theorem le_intervalLo_of_mem {cuts : Finset ℕ} {i c : ℕ} (hc : c ∈ cuts) (hci : c ≤ i) :
    c ≤ intervalLo cuts i := by
  unfold intervalLo
  exact Finset.le_max' _ c (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hc, hci⟩)

theorem lt_intervalHi (k : ℕ) (cuts : Finset ℕ) (i : ℕ) (hi : i < k) :
    i < intervalHi k cuts i hi := by
  unfold intervalHi
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem intervalHi_le (k : ℕ) (cuts : Finset ℕ) (i : ℕ) (hi : i < k) :
    intervalHi k cuts i hi ≤ k := by
  unfold intervalHi
  exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hi⟩)

theorem intervalHi_mem (k : ℕ) (cuts : Finset ℕ) (i : ℕ) (hi : i < k) :
    intervalHi k cuts i hi = k ∨ intervalHi k cuts i hi ∈ cuts := by
  unfold intervalHi
  exact Finset.mem_insert.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

theorem intervalHi_le_of_mem {k : ℕ} {cuts : Finset ℕ} {i c : ℕ} (hi : i < k)
    (hc : c ∈ cuts) (hic : i < c) :
    intervalHi k cuts i hi ≤ c := by
  unfold intervalHi
  exact Finset.min'_le _ c (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hc, hic⟩)

theorem no_cut_inside (k : ℕ) (cuts : Finset ℕ) (i : ℕ) (hi : i < k) :
    ∀ c ∈ cuts, ¬ (intervalLo cuts i < c ∧ c < intervalHi k cuts i hi) := by
  intro c hc ⟨h1, h2⟩
  by_cases hci : c ≤ i
  · have := le_intervalLo_of_mem hc hci; omega
  · have := intervalHi_le_of_mem hi hc (by omega); omega

theorem intervalLo_eq_of_bounds {cuts : Finset ℕ} {i lo : ℕ}
    (hlo_le : lo ≤ i) (hlo_mem : lo = 0 ∨ lo ∈ cuts)
    (hno : ∀ c ∈ cuts, ¬ (lo < c ∧ c ≤ i)) :
    intervalLo cuts i = lo := by
  apply le_antisymm
  · rcases intervalLo_mem cuts i with h0 | hmem
    · omega
    · by_contra hgt; push Not at hgt
      exact hno _ hmem ⟨hgt, intervalLo_le cuts i⟩
  · rcases hlo_mem with rfl | hmem
    · exact Nat.zero_le _
    · exact le_intervalLo_of_mem hmem hlo_le

theorem intervalHi_eq_of_bounds {k : ℕ} {cuts : Finset ℕ} {i hi : ℕ} (hik : i < k)
    (hi_lt : i < hi) (hi_le : hi ≤ k) (hhi_mem : hi = k ∨ hi ∈ cuts)
    (hno : ∀ c ∈ cuts, ¬ (i < c ∧ c < hi)) :
    intervalHi k cuts i hik = hi := by
  apply le_antisymm
  · rcases hhi_mem with hhi_eq | hmem
    · rw [hhi_eq]; exact intervalHi_le k cuts i hik
    · exact intervalHi_le_of_mem hik hmem hi_lt
  · rcases intervalHi_mem k cuts i hik with hk | hmem
    · omega
    · by_contra hlt; push Not at hlt
      exact hno _ hmem ⟨lt_intervalHi k cuts i hik, hlt⟩

theorem intervalLo_empty (i : ℕ) : intervalLo ∅ i = 0 :=
  intervalLo_eq_of_bounds (Nat.zero_le _) (Or.inl rfl) (fun _ h => by cases h)

theorem intervalHi_empty (k i : ℕ) (hi : i < k) : intervalHi k ∅ i hi = k :=
  intervalHi_eq_of_bounds hi hi (le_refl _) (Or.inl rfl) (fun _ h => by cases h)

theorem interval_eq_of_mem {k : ℕ} {cuts : Finset ℕ} {i j : ℕ} (hi : i < k) (hj : j < k)
    (h1 : intervalLo cuts i ≤ j) (h2 : j < intervalHi k cuts i hi) :
    intervalLo cuts j = intervalLo cuts i ∧ intervalHi k cuts j hj = intervalHi k cuts i hi := by
  constructor
  · apply intervalLo_eq_of_bounds h1 (intervalLo_mem cuts i)
    intro c hc ⟨hc1, hc2⟩
    exact no_cut_inside k cuts i hi c hc ⟨hc1, lt_of_le_of_lt hc2 h2⟩
  · apply intervalHi_eq_of_bounds hj h2 (intervalHi_le k cuts i hi) (intervalHi_mem k cuts i hi)
    intro c hc ⟨hc1, hc2⟩
    exact no_cut_inside k cuts i hi c hc ⟨lt_of_le_of_lt h1 hc1, hc2⟩

theorem interval_insert_cases {k : ℕ} {cuts : Finset ℕ} {pos : ℕ}
    (hpos0 : 0 < pos) (hpos_lt : pos < k) (hpos_not : pos ∉ cuts) :
    let lo := intervalLo cuts pos
    let hi := intervalHi k cuts pos hpos_lt
    lo < pos ∧ pos < hi ∧
    (∀ j (hj : j < k), j < lo ∨ hi ≤ j →
      intervalLo (insert pos cuts) j = intervalLo cuts j ∧
      intervalHi k (insert pos cuts) j hj = intervalHi k cuts j hj) ∧
    (∀ j (hj : j < k), lo ≤ j → j < pos →
      intervalLo (insert pos cuts) j = lo ∧
      intervalHi k (insert pos cuts) j hj = pos) ∧
    (∀ j (hj : j < k), pos ≤ j → j < hi →
      intervalLo (insert pos cuts) j = pos ∧
      intervalHi k (insert pos cuts) j hj = hi) := by
  set lo := intervalLo cuts pos
  set hi := intervalHi k cuts pos hpos_lt
  have hlo_lt : lo < pos := by
    have hle := intervalLo_le cuts pos
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      rcases intervalLo_mem cuts pos with h0 | hmem
      · omega
      · rw [h] at hmem; exact hpos_not hmem
  have hhi_gt : pos < hi := lt_intervalHi k cuts pos hpos_lt
  have hhi_le : hi ≤ k := intervalHi_le k cuts pos hpos_lt
  refine ⟨hlo_lt, hhi_gt, ?_, ?_, ?_⟩
  · intro j hj houtside
    have hlo_j := intervalLo_le cuts j
    have hhi_j := lt_intervalHi k cuts j hj
    rcases houtside with hj_lo | hj_hi
    · -- `j < lo`, so `intervalHi cuts j ≤ lo < pos`
      have hhi_le_lo : intervalHi k cuts j hj ≤ lo := by
        rcases intervalLo_mem cuts pos with h0 | hmem
        · omega
        · exact intervalHi_le_of_mem hj hmem hj_lo
      constructor
      · apply intervalLo_eq_of_bounds hlo_j
          (by rcases intervalLo_mem cuts j with h0 | hm; exact Or.inl h0; exact Or.inr (Finset.mem_insert_of_mem hm))
        intro c hc ⟨hc1, hc2⟩
        rcases Finset.mem_insert.mp hc with rfl | hmc
        · omega
        · exact no_cut_inside k cuts j hj c hmc ⟨hc1, lt_of_le_of_lt hc2 hhi_j⟩
      · apply intervalHi_eq_of_bounds hj hhi_j (intervalHi_le k cuts j hj)
          (by rcases intervalHi_mem k cuts j hj with hk | hm; exact Or.inl hk; exact Or.inr (Finset.mem_insert_of_mem hm))
        intro c hc ⟨hc1, hc2⟩
        rcases Finset.mem_insert.mp hc with rfl | hmc
        · omega
        · exact no_cut_inside k cuts j hj c hmc ⟨lt_of_le_of_lt hlo_j hc1, hc2⟩
    · -- `hi ≤ j`, so `pos < hi ≤ intervalLo cuts j`
      have hhi_le_lo : hi ≤ intervalLo cuts j := by
        rcases intervalHi_mem k cuts pos hpos_lt with hk | hmem
        · omega
        · exact le_intervalLo_of_mem hmem hj_hi
      constructor
      · apply intervalLo_eq_of_bounds hlo_j
          (by rcases intervalLo_mem cuts j with h0 | hm; exact Or.inl h0; exact Or.inr (Finset.mem_insert_of_mem hm))
        intro c hc ⟨hc1, hc2⟩
        rcases Finset.mem_insert.mp hc with rfl | hmc
        · omega
        · exact no_cut_inside k cuts j hj c hmc ⟨hc1, lt_of_le_of_lt hc2 hhi_j⟩
      · apply intervalHi_eq_of_bounds hj hhi_j (intervalHi_le k cuts j hj)
          (by rcases intervalHi_mem k cuts j hj with hk | hm; exact Or.inl hk; exact Or.inr (Finset.mem_insert_of_mem hm))
        intro c hc ⟨hc1, hc2⟩
        rcases Finset.mem_insert.mp hc with rfl | hmc
        · omega
        · exact no_cut_inside k cuts j hj c hmc ⟨lt_of_le_of_lt hlo_j hc1, hc2⟩
  · intro j hj h1 h2
    constructor
    · apply intervalLo_eq_of_bounds h1
        (by rcases intervalLo_mem cuts pos with h0 | hm; exact Or.inl h0; exact Or.inr (Finset.mem_insert_of_mem hm))
      intro c hc ⟨hc1, hc2⟩
      rcases Finset.mem_insert.mp hc with rfl | hmc
      · omega
      · exact no_cut_inside k cuts pos hpos_lt c hmc ⟨hc1, by omega⟩
    · apply intervalHi_eq_of_bounds hj h2 (le_of_lt hpos_lt) (Or.inr (Finset.mem_insert_self _ _))
      intro c hc ⟨hc1, hc2⟩
      rcases Finset.mem_insert.mp hc with rfl | hmc
      · omega
      · exact no_cut_inside k cuts pos hpos_lt c hmc ⟨by omega, by omega⟩
  · intro j hj h1 h2
    constructor
    · apply intervalLo_eq_of_bounds h1 (Or.inr (Finset.mem_insert_self _ _))
      intro c hc ⟨hc1, hc2⟩
      rcases Finset.mem_insert.mp hc with rfl | hmc
      · omega
      · exact no_cut_inside k cuts pos hpos_lt c hmc ⟨by omega, by omega⟩
    · apply intervalHi_eq_of_bounds hj h2 hhi_le
        (by rcases intervalHi_mem k cuts pos hpos_lt with hk | hm; exact Or.inl hk; exact Or.inr (Finset.mem_insert_of_mem hm))
      intro c hc ⟨hc1, hc2⟩
      rcases Finset.mem_insert.mp hc with rfl | hmc
      · omega
      · exact no_cut_inside k cuts pos hpos_lt c hmc ⟨by omega, hc2⟩

/-- Exact lexicographic minimum over `[lo, hi)` (for `lo < hi ≤ k`). -/
noncomputable def rangeMin {k : ℕ} (keys : Fin k → WithTop ℝ)
    (lo hi : ℕ) (hlo : lo < hi) (hhi : hi ≤ k) : KeyEntry k :=
  let S : Finset (KeyEntry k) :=
    ((Finset.univ : Finset (Fin k)).filter (fun j => lo ≤ j.val ∧ j.val < hi)).image
      (fun j => KeyEntry.mk (keys j) j)
  have hne : S.Nonempty := by
    refine ⟨⟨keys ⟨lo, by omega⟩, ⟨lo, by omega⟩⟩, Finset.mem_image.mpr ?_⟩
    exact ⟨⟨lo, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, hlo⟩, rfl⟩
  S.min' hne

theorem rangeMin_le {k : ℕ} (keys : Fin k → WithTop ℝ) {lo hi : ℕ}
    (hlo : lo < hi) (hhi : hi ≤ k) (j : Fin k) (hj1 : lo ≤ j.val) (hj2 : j.val < hi) :
    rangeMin keys lo hi hlo hhi ≤ ⟨keys j, j⟩ := by
  unfold rangeMin
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩, rfl⟩)

theorem rangeMin_mem {k : ℕ} (keys : Fin k → WithTop ℝ) {lo hi : ℕ}
    (hlo : lo < hi) (hhi : hi ≤ k) :
    ∃ j : Fin k, lo ≤ j.val ∧ j.val < hi ∧ rangeMin keys lo hi hlo hhi = ⟨keys j, j⟩ := by
  unfold rangeMin
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Finset.min'_mem
    (((Finset.univ : Finset (Fin k)).filter (fun j => lo ≤ j.val ∧ j.val < hi)).image
      (fun j => KeyEntry.mk (keys j) j)) _)
  have hfilt := Finset.mem_filter.mp hj
  exact ⟨j, hfilt.2.1, hfilt.2.2, heq.symm⟩

theorem rangeMin_unique {k : ℕ} (keys : Fin k → WithTop ℝ) {lo hi : ℕ}
    (hlo : lo < hi) (hhi : hi ≤ k) (e : KeyEntry k)
    (hle : ∀ j : Fin k, lo ≤ j.val → j.val < hi → e ≤ ⟨keys j, j⟩)
    (hmem : ∃ j : Fin k, lo ≤ j.val ∧ j.val < hi ∧ e = ⟨keys j, j⟩) :
    e = rangeMin keys lo hi hlo hhi := by
  apply le_antisymm
  · obtain ⟨j, hj1, hj2, heq⟩ := rangeMin_mem keys hlo hhi
    rw [heq]; exact hle j hj1 hj2
  · obtain ⟨j, hj1, hj2, heq⟩ := hmem
    rw [heq]; exact rangeMin_le keys hlo hhi j hj1 hj2

theorem rangeMin_union {k : ℕ} (keys : Fin k → WithTop ℝ) {lo mid hi : ℕ}
    (h1 : lo < mid) (h2 : mid < hi) (hhi : hi ≤ k) :
    rangeMin keys lo hi (lt_trans h1 h2) hhi =
      min (rangeMin keys lo mid h1 (by omega)) (rangeMin keys mid hi h2 hhi) := by
  symm
  apply rangeMin_unique
  · intro j hj1 hj2
    by_cases hjm : j.val < mid
    · exact le_trans (min_le_left _ _) (rangeMin_le keys h1 (by omega) j hj1 hjm)
    · exact le_trans (min_le_right _ _) (rangeMin_le keys h2 hhi j (by omega) hj2)
  · by_cases hle : rangeMin keys lo mid h1 (by omega) ≤ rangeMin keys mid hi h2 hhi
    · rw [min_eq_left hle]
      obtain ⟨j, hj1, hj2, heq⟩ := rangeMin_mem keys h1 (by omega)
      exact ⟨j, hj1, lt_trans hj2 h2, heq⟩
    · rw [min_eq_right (le_of_not_ge hle)]
      obtain ⟨j, hj1, hj2, heq⟩ := rangeMin_mem keys h2 hhi
      exact ⟨j, le_trans (le_of_lt h1) hj1, hj2, heq⟩

theorem rangeMin_decrease_in {k : ℕ} (keys : Fin k → WithTop ℝ) {lo hi : ℕ}
    (hlo : lo < hi) (hhi : hi ≤ k) (i : Fin k) (val : WithTop ℝ)
    (hi1 : lo ≤ i.val) (hi2 : i.val < hi) :
    rangeMin (Function.update keys i (min (keys i) val)) lo hi hlo hhi =
      min (rangeMin keys lo hi hlo hhi) ⟨val, i⟩ := by
  symm
  apply rangeMin_unique
  · intro j hj1 hj2
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      by_cases hv : keys j ≤ val
      · rw [min_eq_left hv]
        exact le_trans (min_le_left _ _) (rangeMin_le keys hlo hhi j hj1 hj2)
      · rw [min_eq_right (le_of_not_ge hv)]
        exact min_le_right _ _
    · simp only [Function.update_of_ne hji]
      exact le_trans (min_le_left _ _) (rangeMin_le keys hlo hhi j hj1 hj2)
  · by_cases hle : rangeMin keys lo hi hlo hhi ≤ ⟨val, i⟩
    · rw [min_eq_left hle]
      obtain ⟨j, hj1, hj2, heq⟩ := rangeMin_mem keys hlo hhi
      by_cases hji : j = i
      · subst hji
        refine ⟨j, hj1, hj2, ?_⟩
        rw [heq, Function.update_self]
        have hkv : keys j ≤ val := by
          rw [heq, KeyEntry.le_iff] at hle
          rcases hle with hlt | ⟨heqk, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heqk
        rw [min_eq_left hkv]
      · exact ⟨j, hj1, hj2, by rw [heq, Function.update_of_ne hji]⟩
    · rw [min_eq_right (le_of_not_ge hle)]
      refine ⟨i, hi1, hi2, ?_⟩
      rw [Function.update_self]
      have hvk : val ≤ keys i := by
        have h1 : ⟨val, i⟩ ≤ rangeMin keys lo hi hlo hhi := le_of_not_ge hle
        have h2 := le_trans h1 (rangeMin_le keys hlo hhi i hi1 hi2)
        rw [KeyEntry.le_iff] at h2
        rcases h2 with hlt | ⟨heqk, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heqk
      rw [min_eq_right hvk]

theorem rangeMin_decrease_out {k : ℕ} (keys : Fin k → WithTop ℝ) {lo hi : ℕ}
    (hlo : lo < hi) (hhi : hi ≤ k) (i : Fin k) (val : WithTop ℝ)
    (hout : ¬ (lo ≤ i.val ∧ i.val < hi)) :
    rangeMin (Function.update keys i (min (keys i) val)) lo hi hlo hhi =
      rangeMin keys lo hi hlo hhi := by
  symm
  apply rangeMin_unique
  · intro j hj1 hj2
    have hji : j ≠ i := fun h => hout (h ▸ ⟨hj1, hj2⟩)
    rw [Function.update_of_ne hji]
    exact rangeMin_le keys hlo hhi j hj1 hj2
  · obtain ⟨j, hj1, hj2, heq⟩ := rangeMin_mem keys hlo hhi
    have hji : j ≠ i := fun h => hout (h ▸ ⟨hj1, hj2⟩)
    exact ⟨j, hj1, hj2, by rw [heq, Function.update_of_ne hji]⟩

/-- Congruence for `rangeMin` avoiding `whnf` unfolding of `WithTop ℝ`. -/
private theorem rangeMin_congr {k : ℕ} (keys : Fin k → WithTop ℝ)
    {l1 r1 l2 r2 : ℕ} (h1 : l1 < r1) (h2 : r1 ≤ k) (h3 : l2 < r2) (h4 : r2 ≤ k)
    (hl : l1 = l2) (hr : r1 = r2) :
    rangeMin keys l1 r1 h1 h2 = rangeMin keys l2 r2 h3 h4 := by
  subst hl; subst hr; rfl

/-- Exact mathematical minimum of `i`'s current live interval under `(keys, cuts)`. -/
noncomputable def specFindMin {k : ℕ} (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ) (i : Fin k) :
    KeyEntry k :=
  rangeMin keys (intervalLo cuts i.val) (intervalHi k cuts i.val i.isLt)
    (lt_of_le_of_lt (intervalLo_le cuts i.val) (lt_intervalHi k cuts i.val i.isLt))
    (intervalHi_le k cuts i.val i.isLt)

/-! ## Section 3: Composable Split--Findmin Family Interface -/

/-- A split--findmin operation on `k` records. -/
inductive SFMOp (k : ℕ) where
  | split (pos : Fin k)
  | decrease (i : Fin k) (val : WithTop ℝ)
  | findMin (i : Fin k)

/-- Count of `decrease` operations in a sequence. -/
def SFMOp.numDecreases {k : ℕ} : List (SFMOp k) → ℕ
  | [] => 0
  | .decrease _ _ :: rest => 1 + numDecreases rest
  | _ :: rest => numDecreases rest

/-- Count of `findMin` operations in a sequence. -/
def SFMOp.numQueries {k : ℕ} : List (SFMOp k) → ℕ
  | [] => 0
  | .findMin _ :: rest => 1 + numQueries rest
  | _ :: rest => numQueries rest

/-- Validity of an operation sequence starting from cut set `cuts`: every
`split pos` must cut strictly inside a current live interval (`0 < pos.val` and
`pos.val ∉ cuts`). -/
def ValidOps {k : ℕ} : Finset ℕ → List (SFMOp k) → Prop
  | _, [] => True
  | cuts, .split pos :: rest =>
      0 < pos.val ∧ pos.val ∉ cuts ∧ ValidOps (insert pos.val cuts) rest
  | cuts, .decrease _ _ :: rest => ValidOps cuts rest
  | cuts, .findMin _ :: rest => ValidOps cuts rest

/-- Exact specification answers for all `findMin` queries in an operation sequence. -/
noncomputable def specRun {k : ℕ} (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ) :
    List (SFMOp k) → List (KeyEntry k)
  | [] => []
  | .split pos :: rest => specRun keys (insert pos.val cuts) rest
  | .decrease i val :: rest =>
      specRun (Function.update keys i (min (keys i) val)) cuts rest
  | .findMin i :: rest => specFindMin keys cuts i :: specRun keys cuts rest

/-- A family of split--findmin implementations parameterized by `k ≥ 1`,
equipped with an invariant `Valid`, a remaining amortized budget `remCost`,
and exact correctness + worst-case/amortized cost laws. -/
structure SFMFamily where
  State : (k : ℕ) → (1 ≤ k) → Type
  Valid : ∀ {k hk}, State k hk → (Fin k → WithTop ℝ) → Finset ℕ → Prop
  remCost : ∀ {k hk}, State k hk → ℕ
  budgetPerElem : ℕ → ℕ
  budgetPerElem_mono : Monotone budgetPerElem
  decCost : ℕ
  findCost : ℕ
  descCost : ℕ
  init : ∀ {k hk}, (Fin k → WithTop ℝ) → Comp (State k hk)
  split : ∀ {k hk}, State k hk → Fin k → Comp (State k hk)
  decrease : ∀ {k hk}, State k hk → Fin k → WithTop ℝ → Comp (State k hk)
  findMin : ∀ {k hk}, State k hk → Fin k → Comp (KeyEntry k)
  descId : ∀ {k hk}, State k hk → Fin k → Comp ℕ
  init_valid : ∀ {k hk} (keys : Fin k → WithTop ℝ),
    Valid (init (k := k) (hk := hk) keys).val keys ∅
  init_cost : ∀ {k hk} (keys : Fin k → WithTop ℝ),
    (init (k := k) (hk := hk) keys).cost + remCost (init (k := k) (hk := hk) keys).val ≤
      k * budgetPerElem k
  split_valid : ∀ {k hk} (st : State k hk) keys cuts (pos : Fin k),
    ValidCuts k cuts → Valid st keys cuts → 0 < pos.val → pos.val ∉ cuts →
    Valid (split st pos).val keys (insert pos.val cuts)
  split_cost : ∀ {k hk} (st : State k hk) keys cuts (pos : Fin k),
    ValidCuts k cuts → Valid st keys cuts → 0 < pos.val → pos.val ∉ cuts →
    (split st pos).cost + remCost (split st pos).val ≤ remCost st
  decrease_valid : ∀ {k hk} (st : State k hk) keys cuts (i : Fin k) (val : WithTop ℝ),
    ValidCuts k cuts → Valid st keys cuts →
    Valid (decrease st i val).val (Function.update keys i (min (keys i) val)) cuts
  decrease_cost : ∀ {k hk} (st : State k hk) keys cuts (i : Fin k) (val : WithTop ℝ),
    ValidCuts k cuts → Valid st keys cuts →
    (decrease st i val).cost ≤ decCost ∧ remCost (decrease st i val).val ≤ remCost st
  findMin_spec : ∀ {k hk} (st : State k hk) keys cuts (i : Fin k),
    ValidCuts k cuts → Valid st keys cuts →
    (findMin st i).val = specFindMin keys cuts i ∧ (findMin st i).cost ≤ findCost
  descId_spec : ∀ {k hk} (st : State k hk) keys cuts (i : Fin k),
    ValidCuts k cuts → Valid st keys cuts →
    (descId st i).val = intervalLo cuts i.val ∧ (descId st i).cost ≤ descCost

namespace SFMFamily

/-- Aggregate init + splits budget `k * budgetPerElem k`. -/
def initSplitBudget (F : SFMFamily) (k : ℕ) : ℕ := k * F.budgetPerElem k

/-- Execute a sequence of `SFMOp k` starting from state `st`, collecting all
`findMin` answers and accumulating the `Comp` trace. -/
def runOpsFrom (F : SFMFamily) {k : ℕ} {hk : 1 ≤ k} :
    F.State k hk → List (SFMOp k) → Comp (List (KeyEntry k))
  | _, [] => Comp.pure []
  | st, .split pos :: rest =>
      Comp.bind (F.split st pos) fun st' => F.runOpsFrom st' rest
  | st, .decrease i val :: rest =>
      Comp.bind (F.decrease st i val) fun st' => F.runOpsFrom st' rest
  | st, .findMin i :: rest =>
      Comp.bind (F.findMin st i) fun ans =>
      Comp.bind (F.runOpsFrom st rest) fun restAns =>
      Comp.pure (ans :: restAns)

/-- Initialize on `keys` and run an entire sequence of operations `ops`. -/
def runSequence (F : SFMFamily) {k : ℕ} (hk : 1 ≤ k)
    (keys : Fin k → WithTop ℝ) (ops : List (SFMOp k)) : Comp (List (KeyEntry k)) :=
  Comp.bind (F.init (k := k) (hk := hk) keys) fun st => F.runOpsFrom st ops

private theorem runOpsFrom_spec (F : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (ops : List (SFMOp k)) :
    ∀ (st : F.State k hk) (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ),
      ValidCuts k cuts → F.Valid st keys cuts → ValidOps cuts ops →
      (F.runOpsFrom st ops).val = specRun keys cuts ops ∧
      (F.runOpsFrom st ops).cost ≤
        F.remCost st + SFMOp.numDecreases ops * F.decCost + SFMOp.numQueries ops * F.findCost := by
  induction ops with
  | nil =>
    intro st keys cuts _ _ _
    simp [runOpsFrom, specRun, SFMOp.numDecreases, SFMOp.numQueries]
  | cons op rest ih =>
    intro st keys cuts hvc hval hvops
    cases op with
    | split pos =>
      obtain ⟨hpos0, hpos_not, hvrest⟩ := hvops
      have hvc' := validCuts_insert hvc hpos0 pos.isLt
      have hval' := F.split_valid st keys cuts pos hvc hval hpos0 hpos_not
      have hcost := F.split_cost st keys cuts pos hvc hval hpos0 hpos_not
      have ⟨hres, hrcost⟩ := ih (F.split st pos).val keys (insert pos.val cuts) hvc' hval' hvrest
      simp only [runOpsFrom, specRun, SFMOp.numDecreases, SFMOp.numQueries,
        Comp.bind_val', Comp.bind_cost']
      exact ⟨hres, by omega⟩
    | decrease i val =>
      have hval' := F.decrease_valid st keys cuts i val hvc hval
      have ⟨hdcost, hrem⟩ := F.decrease_cost st keys cuts i val hvc hval
      have ⟨hres, hrcost⟩ := ih (F.decrease st i val).val
        (Function.update keys i (min (keys i) val)) cuts hvc hval' hvops
      simp only [runOpsFrom, specRun, SFMOp.numDecreases, SFMOp.numQueries,
        Comp.bind_val', Comp.bind_cost']
      refine ⟨hres, ?_⟩
      have : (1 + SFMOp.numDecreases rest) * F.decCost = F.decCost + SFMOp.numDecreases rest * F.decCost := by ring
      omega
    | findMin i =>
      have ⟨hans, hfcost⟩ := F.findMin_spec st keys cuts i hvc hval
      have ⟨hres, hrcost⟩ := ih st keys cuts hvc hval hvops
      simp only [runOpsFrom, specRun, SFMOp.numDecreases, SFMOp.numQueries,
        Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost]
      refine ⟨by rw [hans, hres], ?_⟩
      have : (1 + SFMOp.numQueries rest) * F.findCost = F.findCost + SFMOp.numQueries rest * F.findCost := by ring
      omega

/-- Exact correctness and aggregate cost bound for running any valid sequence
on any `SFMFamily`. -/
theorem runSequence_spec (F : SFMFamily) {k : ℕ} (hk : 1 ≤ k)
    (keys : Fin k → WithTop ℝ) (ops : List (SFMOp k)) (hv : ValidOps ∅ ops) :
    (F.runSequence hk keys ops).val = specRun keys ∅ ops ∧
    (F.runSequence hk keys ops).cost ≤
      F.initSplitBudget k + SFMOp.numDecreases ops * F.decCost + SFMOp.numQueries ops * F.findCost := by
  unfold runSequence
  simp only [Comp.bind_val', Comp.bind_cost']
  have hval := F.init_valid (k := k) (hk := hk) keys
  have hcost := F.init_cost (k := k) (hk := hk) keys
  have ⟨hres, hrcost⟩ := F.runOpsFrom_spec ops (F.init (k := k) (hk := hk) keys).val keys ∅
    (validCuts_empty k) hval hv
  dsimp only [initSplitBudget]
  exact ⟨hres, by omega⟩

end SFMFamily

/-! ## Section 4: Dyadic Representation (Lemma 3.10 / `lem:dyadic-minima`) -/

section DyadicMinima

/-- A node `(level, idx)` in the padded power-of-two binary tree, covering
the dyadic interval `[idx * 2^level, (idx + 1) * 2^level)`. -/
structure DyadicNode where
  level : ℕ
  idx : ℕ
  deriving DecidableEq

def DyadicNode.lo (u : DyadicNode) : ℕ := u.idx * 2 ^ u.level
def DyadicNode.hi (u : DyadicNode) : ℕ := (u.idx + 1) * 2 ^ u.level

theorem DyadicNode.lo_lt_hi (u : DyadicNode) : u.lo < u.hi := by
  unfold lo hi
  have hpos : 0 < 2 ^ u.level := by positivity
  have : (u.idx + 1) * 2 ^ u.level = u.idx * 2 ^ u.level + 2 ^ u.level := by ring
  omega

/-- Read stored candidates and compare each with the running minimum. -/
noncomputable def foldStoredMin {ι : Type} {k : ℕ}
    (read : ι → Comp (KeyEntry k)) : List ι → KeyEntry k → Comp (KeyEntry k)
  | [], best => Comp.pure best
  | i :: rest, best => Comp.bind (read i) fun candidate =>
      Comp.bind (KeyEntry.compMin best candidate) fun next => foldStoredMin read rest next

theorem foldStoredMin_cost {ι : Type} {k : ℕ} (read : ι → Comp (KeyEntry k))
    (R : ℕ) (hr : ∀ i, (read i).cost ≤ R) (items : List ι) (best : KeyEntry k) :
    (foldStoredMin read items best).cost ≤ (R+4)*items.length := by
  induction items generalizing best with
  | nil => simp [foldStoredMin]
  | cons i rest ih =>
    have h:=hr i
    have hn:=ih (KeyEntry.compMin best (read i).val).val
    simp only [foldStoredMin,Comp.bind_cost',KeyEntry.compMin_cost,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem foldStoredMin_le_initial {ι : Type} {k : ℕ} (read : ι → Comp (KeyEntry k))
    (items : List ι) (best : KeyEntry k) : (foldStoredMin read items best).val ≤ best := by
  induction items generalizing best with
  | nil => exact le_rfl
  | cons i rest ih =>
    simp only [foldStoredMin,Comp.bind_val']
    exact (ih _).trans (by rw [KeyEntry.compMin_val]; exact min_le_left _ _)

theorem foldStoredMin_le_item {ι : Type} {k : ℕ} (read : ι → Comp (KeyEntry k))
    (items : List ι) (best : KeyEntry k) (i : ι) (hi : i∈items) :
    (foldStoredMin read items best).val ≤ (read i).val := by
  induction items generalizing best with
  | nil => cases hi
  | cons j rest ih =>
    simp only [foldStoredMin,Comp.bind_val']
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (foldStoredMin_le_initial read rest _).trans
        (by rw [KeyEntry.compMin_val]; exact min_le_right _ _)
    · exact ih _ hi

theorem foldStoredMin_choice {ι : Type} {k : ℕ} (read : ι → Comp (KeyEntry k))
    (items : List ι) (best : KeyEntry k) :
    (foldStoredMin read items best).val = best ∨
      ∃ i∈items, (foldStoredMin read items best).val=(read i).val := by
  induction items generalizing best with
  | nil => exact Or.inl rfl
  | cons i rest ih =>
    simp only [foldStoredMin,Comp.bind_val',KeyEntry.compMin_val]
    rcases ih (min best (read i).val) with h | ⟨j,hj,he⟩
    · by_cases hc : best≤(read i).val
      · exact Or.inl (h.trans (min_eq_left hc))
      · exact Or.inr ⟨i,List.mem_cons_self ..,h.trans (min_eq_right (le_of_not_ge hc))⟩
    · exact Or.inr ⟨j,List.mem_cons_of_mem i hj,he⟩

/-- One record read from an exposed dyadic node. Only combinatorial offsets
are used as addresses. -/
noncomputable def readRangeMinimumRecord {k : ℕ} (keys : Fin k → WithTop ℝ)
    (lo hi : ℕ) (hhi : hi≤k) (offset : Fin (hi-lo)) : Comp (KeyEntry k) :=
  have hj : lo+offset.val<k := by omega
  Comp.bind (Comp.emit .wordAdd (⟨lo+offset.val,hj⟩ : Fin k)) fun index =>
    Comp.bind (Comp.emit .arrayRead (keys index)) fun value => Comp.pure ⟨value,index⟩

@[simp] theorem readRangeMinimumRecord_val {k : ℕ} (keys : Fin k → WithTop ℝ)
    (lo hi : ℕ) (hhi : hi≤k) (offset : Fin (hi-lo)) :
    (readRangeMinimumRecord keys lo hi hhi offset).val =
      ⟨keys ⟨lo+offset.val,by omega⟩,⟨lo+offset.val,by omega⟩⟩ := rfl

@[simp] theorem readRangeMinimumRecord_cost {k : ℕ} (keys : Fin k → WithTop ℝ)
    (lo hi : ℕ) (hhi : hi≤k) (offset : Fin (hi-lo)) :
    (readRangeMinimumRecord keys lo hi hhi offset).cost=2 := rfl

/-- Initialize the minimum of a newly exposed node by scanning its members,
without calling the mathematical minimum operation. -/
noncomputable def scanRangeMinimum {k : ℕ} (keys : Fin k → WithTop ℝ)
    (lo hi : ℕ) (hlo : lo<hi) (hhi : hi≤k) : Comp (KeyEntry k) :=
  Comp.bind (Comp.emit .arrayRead (keys ⟨lo,by omega⟩)) fun first =>
    foldStoredMin (readRangeMinimumRecord keys lo hi hhi) (List.finRange (hi-lo))
      ⟨first,⟨lo,by omega⟩⟩

theorem scanRangeMinimum_cost {k : ℕ} (keys : Fin k → WithTop ℝ)
    (lo hi : ℕ) (hlo : lo<hi) (hhi : hi≤k) :
    (scanRangeMinimum keys lo hi hlo hhi).cost ≤ 1+6*(hi-lo) := by
  have h:=foldStoredMin_cost (readRangeMinimumRecord keys lo hi hhi) 2
    (by intro i; exact le_rfl) (List.finRange (hi-lo)) ⟨keys ⟨lo,by omega⟩,⟨lo,by omega⟩⟩
  simp only [List.length_finRange] at h
  simpa only [scanRangeMinimum,Comp.bind_cost',Comp.emit_cost,Comp.emit_val] using Nat.add_le_add_left h 1

theorem scanRangeMinimum_val {k : ℕ} (keys : Fin k → WithTop ℝ)
    (lo hi : ℕ) (hlo : lo<hi) (hhi : hi≤k) :
    (scanRangeMinimum keys lo hi hlo hhi).val = rangeMin keys lo hi hlo hhi := by
  apply rangeMin_unique keys hlo hhi
  · intro j hjlo hjhi
    let offset : Fin (hi-lo) := ⟨j.val-lo,by omega⟩
    have h:=foldStoredMin_le_item (readRangeMinimumRecord keys lo hi hhi)
      (List.finRange (hi-lo)) ⟨keys ⟨lo,by omega⟩,⟨lo,by omega⟩⟩ offset (List.mem_finRange offset)
    have he : (⟨lo+offset.val,by omega⟩ : Fin k)=j := by apply Fin.ext; dsimp [offset]; omega
    simpa only [scanRangeMinimum,Comp.bind_val',Comp.emit_val,readRangeMinimumRecord_val,he] using h
  · have h:=foldStoredMin_choice (readRangeMinimumRecord keys lo hi hhi)
      (List.finRange (hi-lo)) ⟨keys ⟨lo,by omega⟩,⟨lo,by omega⟩⟩
    rcases h with h | ⟨offset,_,h⟩
    · exact ⟨⟨lo,by omega⟩,le_rfl,hlo,h⟩
    · exact ⟨⟨lo+offset.val,by omega⟩,(by dsimp; omega),(by dsimp; omega),h⟩

/-- Recompute a descriptor from its cached maximal-node minima; its work
scales with the number of nodes, not the length of the represented interval. -/
noncomputable def scanCachedNodeMinima {k : ℕ} (cache : DyadicNode → KeyEntry k)
    (nodes : List DyadicNode) (initial : KeyEntry k) : Comp (KeyEntry k) :=
  foldStoredMin (fun node=>Comp.emit .arrayRead (cache node)) nodes initial

theorem scanCachedNodeMinima_cost {k : ℕ} (cache : DyadicNode → KeyEntry k)
    (nodes : List DyadicNode) (initial : KeyEntry k) :
    (scanCachedNodeMinima cache nodes initial).cost ≤ 5*nodes.length :=
  foldStoredMin_cost _ 1 (fun _=>le_rfl) nodes initial

theorem scanCachedNodeMinima_le {k : ℕ} (cache : DyadicNode → KeyEntry k)
    (nodes : List DyadicNode) (initial : KeyEntry k) (node : DyadicNode) (hn : node∈nodes) :
    (scanCachedNodeMinima cache nodes initial).val≤cache node :=
  foldStoredMin_le_item _ nodes initial node hn

/-- A descriptor minimum is reconstructed from cached node minima and the
coverage invariant. No scan of the whole represented interval is performed. -/
theorem scanCachedNodeMinima_range {k : ℕ} (keys : Fin k → WithTop ℝ)
    (cache : DyadicNode → KeyEntry k) (nodes : List DyadicNode)
    (initial : KeyEntry k) (lo hi : ℕ) (hlo : lo<hi) (hhi : hi≤k)
    (hinit : ∃ j : Fin k, lo≤j.val ∧ j.val<hi ∧ initial=⟨keys j,j⟩)
    (hcache : ∀ node∈nodes, ∃ (hn : node.lo<node.hi) (hk : node.hi≤k),
      cache node=rangeMin keys node.lo node.hi hn hk ∧ lo≤node.lo ∧ node.hi≤hi)
    (hcover : ∀ j : Fin k, lo≤j.val → j.val<hi →
      ∃ node∈nodes, node.lo≤j.val ∧ j.val<node.hi) :
    (scanCachedNodeMinima cache nodes initial).val=rangeMin keys lo hi hlo hhi := by
  apply rangeMin_unique keys hlo hhi
  · intro j hjlo hjhi
    obtain ⟨node,hnodes,hj1,hj2⟩:=hcover j hjlo hjhi
    obtain ⟨hn,hk,he,_,_⟩:=hcache node hnodes
    exact (scanCachedNodeMinima_le cache nodes initial node hnodes).trans
      (by rw [he]; exact rangeMin_le keys hn hk j hj1 hj2)
  · rcases foldStoredMin_choice (fun node=>Comp.emit .arrayRead (cache node)) nodes initial
      with he | ⟨node,hnodes,he⟩
    · obtain ⟨j,hj1,hj2,hj⟩:=hinit
      exact ⟨j,hj1,hj2,he.trans hj⟩
    · obtain ⟨hn,hk,hm,hlo',hhi'⟩:=hcache node hnodes
      obtain ⟨j,hj1,hj2,hj⟩:=rangeMin_mem keys hn hk
      exact ⟨j,hlo'.trans hj1,hj2.trans_le hhi',he.trans (hm.trans hj)⟩


/-- Ordered maximal dyadic nodes inside node `(level, idx)` contained in `[l, r)`. -/
def dyadicDecompFrom : ℕ → ℕ → ℕ → ℕ → List DyadicNode
  | level, idx, l, r =>
    let a := idx * 2 ^ level
    let b := (idx + 1) * 2 ^ level
    if r ≤ a ∨ b ≤ l then []
    else if l ≤ a ∧ b ≤ r then [⟨level, idx⟩]
    else match level with
      | 0 => []
      | d + 1 => dyadicDecompFrom d (2 * idx) l r ++ dyadicDecompFrom d (2 * idx + 1) l r

/-- Ordered maximal dyadic nodes of `[l, r)` in the binary tree of height `h`. -/
def dyadicDecomp (h l r : ℕ) : List DyadicNode := dyadicDecompFrom h 0 l r

private theorem dyadicDecompFrom_bounds :
    ∀ level idx l r u, u ∈ dyadicDecompFrom level idx l r →
      l ≤ u.lo ∧ u.lo < u.hi ∧ u.hi ≤ r ∧ u.level ≤ level ∧
      idx * 2 ^ level ≤ u.lo ∧ u.hi ≤ (idx + 1) * 2 ^ level
  | level, idx, l, r, u, hu => by
    unfold dyadicDecompFrom at hu
    dsimp only at hu
    split_ifs at hu with h1 h2
    · cases hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact ⟨h2.1, DyadicNode.lo_lt_hi _, h2.2, le_refl _, le_refl _, le_refl _⟩
    · cases level with
      | zero => cases hu
      | succ d =>
        have hL : 2 * idx * 2 ^ d = idx * 2 ^ (d + 1) := by rw [pow_succ]; ring
        have hM : (2 * idx + 1) * 2 ^ d ≤ (idx + 1) * 2 ^ (d + 1) := by
          have : (idx + 1) * 2 ^ (d + 1) = (2 * idx + 1) * 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
          rw [this]; exact Nat.le_add_right _ _
        have hM' : idx * 2 ^ (d + 1) ≤ (2 * idx + 1) * 2 ^ d := by
          have : (2 * idx + 1) * 2 ^ d = idx * 2 ^ (d + 1) + 2 ^ d := by rw [pow_succ]; ring
          rw [this]; exact Nat.le_add_right _ _
        have hR : (2 * idx + 1 + 1) * 2 ^ d = (idx + 1) * 2 ^ (d + 1) := by rw [pow_succ]; ring
        rcases List.mem_append.mp hu with hmem | hmem
        · have ih := dyadicDecompFrom_bounds d (2 * idx) l r u hmem
          exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega, by omega, by omega⟩
        · have ih := dyadicDecompFrom_bounds d (2 * idx + 1) l r u hmem
          exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega, by omega, by omega⟩

private theorem dyadicDecompFrom_strict_level (level idx l r : ℕ)
    (hnot : ¬ (l ≤ idx * 2 ^ level ∧ (idx + 1) * 2 ^ level ≤ r)) :
    ∀ u ∈ dyadicDecompFrom level idx l r, u.level < level := by
  intro u hu
  unfold dyadicDecompFrom at hu
  dsimp only at hu
  by_cases h1 : r ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ l
  · simp only [h1, ↓reduceIte] at hu; cases hu
  · simp only [h1, hnot, ↓reduceIte] at hu
    cases level with
    | zero => cases hu
    | succ d =>
      rcases List.mem_append.mp hu with hmem | hmem
      · have := (dyadicDecompFrom_bounds d (2 * idx) l r u hmem).2.2.2.1; omega
      · have := (dyadicDecompFrom_bounds d (2 * idx + 1) l r u hmem).2.2.2.1; omega

private theorem dyadicDecompFrom_cover :
    ∀ level idx l r x,
      l ≤ x → x < r → idx * 2 ^ level ≤ x → x < (idx + 1) * 2 ^ level →
      ∃ u ∈ dyadicDecompFrom level idx l r, u.lo ≤ x ∧ x < u.hi
  | level, idx, l, r, x, hxl, hxr, hxa, hxb => by
    unfold dyadicDecompFrom
    dsimp only
    split_ifs with h1 h2
    · omega
    · exact ⟨⟨level, idx⟩, List.mem_cons_self .., hxa, hxb⟩
    · cases level with
      | zero =>
        simp only [pow_zero, mul_one] at hxa hxb h2
        omega
      | succ d =>
        have hL : 2 * idx * 2 ^ d = idx * 2 ^ (d + 1) := by rw [pow_succ]; ring
        have hR : (2 * idx + 1 + 1) * 2 ^ d = (idx + 1) * 2 ^ (d + 1) := by rw [pow_succ]; ring
        by_cases hmid : x < (2 * idx + 1) * 2 ^ d
        · obtain ⟨u, hu, h1', h2'⟩ := dyadicDecompFrom_cover d (2 * idx) l r x hxl hxr (by omega) hmid
          exact ⟨u, List.mem_append_left _ hu, h1', h2'⟩
        · obtain ⟨u, hu, h1', h2'⟩ := dyadicDecompFrom_cover d (2 * idx + 1) l r x hxl hxr (by omega) (by omega)
          exact ⟨u, List.mem_append_right _ hu, h1', h2'⟩

private theorem dyadicDecompFrom_unique :
    ∀ level idx l r u₁ u₂ x,
      u₁ ∈ dyadicDecompFrom level idx l r → u₂ ∈ dyadicDecompFrom level idx l r →
      u₁.lo ≤ x → x < u₁.hi → u₂.lo ≤ x → x < u₂.hi → u₁ = u₂
  | level, idx, l, r, u₁, u₂, x, hu1, hu2, h1a, h1b, h2a, h2b => by
    unfold dyadicDecompFrom at hu1 hu2
    dsimp only at hu1 hu2
    split_ifs at hu1 hu2 with h1 h2
    · cases hu1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1 hu2
      rw [hu1, hu2]
    · cases level with
      | zero => cases hu1
      | succ d =>
        rcases List.mem_append.mp hu1 with h1L | h1R <;>
        rcases List.mem_append.mp hu2 with h2L | h2R
        · exact dyadicDecompFrom_unique d (2 * idx) l r u₁ u₂ x h1L h2L h1a h1b h2a h2b
        · have b1 := (dyadicDecompFrom_bounds d (2 * idx) l r u₁ h1L).2.2.2.2.2
          have b2 := (dyadicDecompFrom_bounds d (2 * idx + 1) l r u₂ h2R).2.2.2.2.1
          omega
        · have b1 := (dyadicDecompFrom_bounds d (2 * idx + 1) l r u₁ h1R).2.2.2.2.1
          have b2 := (dyadicDecompFrom_bounds d (2 * idx) l r u₂ h2L).2.2.2.2.2
          omega
        · exact dyadicDecompFrom_unique d (2 * idx + 1) l r u₁ u₂ x h1R h2R h1a h1b h2a h2b

private theorem dyadicDecompFrom_length_left_aligned :
    ∀ level idx l r, l ≤ idx * 2 ^ level → (dyadicDecompFrom level idx l r).length ≤ level + 1
  | level, idx, l, r, hl => by
    unfold dyadicDecompFrom
    dsimp only
    split_ifs with h1 h2
    · simp
    · simp
    · cases level with
      | zero => simp
      | succ d =>
        simp only [List.length_append]
        have hpow : 0 < 2 ^ d := by positivity
        have hL : 2 * idx * 2 ^ d = idx * 2 ^ (d + 1) := by rw [pow_succ]; ring
        have hmid_eq : (2 * idx + 1) * 2 ^ d = idx * 2 ^ (d + 1) + 2 ^ d := by rw [pow_succ]; ring
        have hR : (idx + 1) * 2 ^ (d + 1) = (2 * idx + 1) * 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        by_cases hrmid : r ≤ (2 * idx + 1) * 2 ^ d
        · have hr_nil : dyadicDecompFrom d (2 * idx + 1) l r = [] := by
            unfold dyadicDecompFrom; simp [hrmid]
          rw [hr_nil, List.length_nil, add_zero]
          have := dyadicDecompFrom_length_left_aligned d (2 * idx) l r (by omega)
          omega
        · have hl_single : dyadicDecompFrom d (2 * idx) l r = [⟨d, 2 * idx⟩] := by
            unfold dyadicDecompFrom
            have h1' : ¬ (r ≤ 2 * idx * 2 ^ d ∨ (2 * idx + 1) * 2 ^ d ≤ l) := by omega
            have h2' : l ≤ 2 * idx * 2 ^ d ∧ (2 * idx + 1) * 2 ^ d ≤ r := by omega
            simp [h1', h2']
          rw [hl_single, List.length_singleton]
          have := dyadicDecompFrom_length_left_aligned d (2 * idx + 1) l r (by omega)
          omega

private theorem dyadicDecompFrom_length_right_aligned :
    ∀ level idx l r, (idx + 1) * 2 ^ level ≤ r → (dyadicDecompFrom level idx l r).length ≤ level + 1
  | level, idx, l, r, hr => by
    unfold dyadicDecompFrom
    dsimp only
    split_ifs with h1 h2
    · simp
    · simp
    · cases level with
      | zero => simp
      | succ d =>
        simp only [List.length_append]
        have hpow : 0 < 2 ^ d := by positivity
        have hL : (2 * idx + 1) * 2 ^ d = idx * 2 ^ (d + 1) + 2 ^ d := by rw [pow_succ]; ring
        have hR : (2 * idx + 1 + 1) * 2 ^ d = (idx + 1) * 2 ^ (d + 1) := by rw [pow_succ]; ring
        have hM2 : (2 * idx + 1 + 1) * 2 ^ d = (2 * idx + 1) * 2 ^ d + 2 ^ d := by ring
        by_cases hlmid : (2 * idx + 1) * 2 ^ d ≤ l
        · have hl_nil : dyadicDecompFrom d (2 * idx) l r = [] := by
            unfold dyadicDecompFrom; simp [hlmid]
          rw [hl_nil, List.length_nil, zero_add]
          have := dyadicDecompFrom_length_right_aligned d (2 * idx + 1) l r (by omega)
          omega
        · have hr_single : dyadicDecompFrom d (2 * idx + 1) l r = [⟨d, 2 * idx + 1⟩] := by
            unfold dyadicDecompFrom
            have h1' : ¬ (r ≤ (2 * idx + 1) * 2 ^ d ∨ (2 * idx + 1 + 1) * 2 ^ d ≤ l) := by omega
            have h2' : l ≤ (2 * idx + 1) * 2 ^ d ∧ (2 * idx + 1 + 1) * 2 ^ d ≤ r := by omega
            simp [h1', h2']
          rw [hr_single, List.length_singleton]
          have := dyadicDecompFrom_length_right_aligned d (2 * idx) l r (by omega)
          omega

theorem dyadicDecompFrom_length_le :
    ∀ level idx l r, (dyadicDecompFrom level idx l r).length ≤ 2 * level + 1
  | level, idx, l, r => by
    unfold dyadicDecompFrom
    dsimp only
    split_ifs with h1 h2
    · simp
    · simp
    · cases level with
      | zero => simp
      | succ d =>
        simp only [List.length_append]
        by_cases hrmid : r ≤ (2 * idx + 1) * 2 ^ d
        · have hr_nil : dyadicDecompFrom d (2 * idx + 1) l r = [] := by
            unfold dyadicDecompFrom; simp [hrmid]
          rw [hr_nil, List.length_nil, add_zero]
          have := dyadicDecompFrom_length_le d (2 * idx) l r; omega
        · by_cases hlmid : (2 * idx + 1) * 2 ^ d ≤ l
          · have hl_nil : dyadicDecompFrom d (2 * idx) l r = [] := by
              unfold dyadicDecompFrom; simp [hlmid]
            rw [hl_nil, List.length_nil, zero_add]
            have := dyadicDecompFrom_length_le d (2 * idx + 1) l r; omega
          · have hL := dyadicDecompFrom_length_right_aligned d (2 * idx) l r (by omega)
            have hR := dyadicDecompFrom_length_left_aligned d (2 * idx + 1) l r (by omega)
            omega

/-- **Split Theorem for Dyadic Decompositions**: splitting `[l, r)` at `pos`
either falls between existing maximal nodes (0 rescans) or cuts a single
straddling node `u` whose replacement nodes all have strictly smaller `level`. -/
theorem dyadicDecompFrom_split :
    ∀ level idx l r pos, l < pos → pos < r →
      (dyadicDecompFrom level idx l r =
          dyadicDecompFrom level idx l pos ++ dyadicDecompFrom level idx pos r ∧
        ∀ u ∈ dyadicDecompFrom level idx l r, u.hi ≤ pos ∨ pos ≤ u.lo) ∨
      (∃ u ∈ dyadicDecompFrom level idx l r,
        u.lo < pos ∧ pos < u.hi ∧
        (∀ v ∈ dyadicDecompFrom u.level u.idx u.lo pos, v.level < u.level) ∧
        (∀ v ∈ dyadicDecompFrom u.level u.idx pos u.hi, v.level < u.level) ∧
        (∀ v ∈ dyadicDecompFrom level idx l pos,
          v ∈ dyadicDecompFrom level idx l r ∨ v ∈ dyadicDecompFrom u.level u.idx u.lo pos) ∧
        (∀ v ∈ dyadicDecompFrom level idx pos r,
          v ∈ dyadicDecompFrom level idx l r ∨ v ∈ dyadicDecompFrom u.level u.idx pos u.hi))
  | level, idx, l, r, pos, hlp, hpr => by
    set a := idx * 2 ^ level
    set b := (idx + 1) * 2 ^ level
    have hab : a < b := by
      have hpos : 0 < 2 ^ level := by positivity
      have hmul : (idx + 1) * 2 ^ level = idx * 2 ^ level + 2 ^ level := by ring
      dsimp only [a, b]; omega
    by_cases hout : r ≤ a ∨ b ≤ l
    · left
      have h1 : dyadicDecompFrom level idx l r = [] := by unfold dyadicDecompFrom; simp [a, b, hout]
      have h2 : dyadicDecompFrom level idx l pos = [] := by
        unfold dyadicDecompFrom; dsimp only; simp only [show pos ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ l by omega, ↓reduceIte]
      have h3 : dyadicDecompFrom level idx pos r = [] := by
        unfold dyadicDecompFrom; dsimp only; simp only [show r ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ pos by omega, ↓reduceIte]
      simp [h1, h2, h3]
    · by_cases hfull : l ≤ a ∧ b ≤ r
      · by_cases hstrad : a < pos ∧ pos < b
        · right
          have hcur : dyadicDecompFrom level idx l r = [⟨level, idx⟩] := by
            unfold dyadicDecompFrom; dsimp only
            simp only [show ¬(r ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ l) from hout,
              show l ≤ idx * 2 ^ level ∧ (idx + 1) * 2 ^ level ≤ r from hfull, and_self, ↓reduceIte]
          -- Note: `dyadicDecompFrom level idx l pos = dyadicDecompFrom level idx a pos` since `l ≤ a`!
          have heqL : ∀ lv ix, a ≤ ix * 2 ^ lv → dyadicDecompFrom lv ix l pos = dyadicDecompFrom lv ix a pos := by
            intro lv
            induction lv with
            | zero =>
              intro ix hix
              unfold dyadicDecompFrom; simp only [pow_zero, mul_one] at hix ⊢
              split_ifs <;> first | rfl | omega
            | succ d ihd =>
              intro ix hix
              unfold dyadicDecompFrom; dsimp only
              have h1iff : (pos ≤ ix * 2 ^ (d + 1) ∨ (ix + 1) * 2 ^ (d + 1) ≤ l) ↔
                  (pos ≤ ix * 2 ^ (d + 1) ∨ (ix + 1) * 2 ^ (d + 1) ≤ a) := by
                have hpos : 0 < 2 ^ (d + 1) := by positivity
                have : (ix + 1) * 2 ^ (d + 1) = ix * 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
                omega
              have h2iff : (l ≤ ix * 2 ^ (d + 1) ∧ (ix + 1) * 2 ^ (d + 1) ≤ pos) ↔
                  (a ≤ ix * 2 ^ (d + 1) ∧ (ix + 1) * 2 ^ (d + 1) ≤ pos) := by omega
              simp only [h1iff, h2iff]
              split_ifs
              · rfl
              · rfl
              · congr 1
                · exact ihd (2 * ix) (by rw [pow_succ] at hix; linarith)
                · exact ihd (2 * ix + 1) (by rw [pow_succ] at hix; nlinarith [pow_pos (by norm_num : 0 < 2) d])
          have heqR : ∀ lv ix, (ix + 1) * 2 ^ lv ≤ b → dyadicDecompFrom lv ix pos r = dyadicDecompFrom lv ix pos b := by
            intro lv
            induction lv with
            | zero =>
              intro ix hix
              unfold dyadicDecompFrom; simp only [pow_zero, mul_one] at hix ⊢
              split_ifs <;> first | rfl | omega
            | succ d ihd =>
              intro ix hix
              unfold dyadicDecompFrom; dsimp only
              have h1iff : (r ≤ ix * 2 ^ (d + 1) ∨ (ix + 1) * 2 ^ (d + 1) ≤ pos) ↔
                  (b ≤ ix * 2 ^ (d + 1) ∨ (ix + 1) * 2 ^ (d + 1) ≤ pos) := by
                have hpos : 0 < 2 ^ (d + 1) := by positivity
                have : (ix + 1) * 2 ^ (d + 1) = ix * 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
                omega
              have h2iff : (pos ≤ ix * 2 ^ (d + 1) ∧ (ix + 1) * 2 ^ (d + 1) ≤ r) ↔
                  (pos ≤ ix * 2 ^ (d + 1) ∧ (ix + 1) * 2 ^ (d + 1) ≤ b) := by omega
              simp only [h1iff, h2iff]
              split_ifs
              · rfl
              · rfl
              · congr 1
                · exact ihd (2 * ix) (by rw [pow_succ] at hix; nlinarith [pow_pos (by norm_num : 0 < 2) d])
                · exact ihd (2 * ix + 1) (by rw [pow_succ] at hix; linarith)
          refine ⟨⟨level, idx⟩, by rw [hcur]; exact List.mem_cons_self .., hstrad.1, hstrad.2,
            dyadicDecompFrom_strict_level level idx a pos (by omega),
            dyadicDecompFrom_strict_level level idx pos b (by omega), ?_, ?_⟩
          · intro v hv; dsimp only [DyadicNode.lo]; right; rwa [← heqL level idx (le_refl _)]
          · intro v hv; dsimp only [DyadicNode.hi]; right; rwa [← heqR level idx (le_refl _)]
        · -- `pos ≤ a` or `b ≤ pos`: `[⟨level, idx⟩]` does not straddle `pos`
          left
          have hcur : dyadicDecompFrom level idx l r = [⟨level, idx⟩] := by
            unfold dyadicDecompFrom; dsimp only
            simp only [show ¬(r ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ l) from hout,
              show l ≤ idx * 2 ^ level ∧ (idx + 1) * 2 ^ level ≤ r from hfull, and_self, ↓reduceIte]
          rcases le_or_gt pos a with hpa | hpa
          · have hL : dyadicDecompFrom level idx l pos = [] := by
              unfold dyadicDecompFrom; dsimp only
              simp only [show pos ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ l from Or.inl hpa, ↓reduceIte]
            have hR : dyadicDecompFrom level idx pos r = [⟨level, idx⟩] := by
              unfold dyadicDecompFrom; dsimp only
              simp only [show ¬(r ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ pos) by omega,
                show pos ≤ idx * 2 ^ level ∧ (idx + 1) * 2 ^ level ≤ r from ⟨hpa, hfull.2⟩, and_self, ↓reduceIte]
            refine ⟨by simp [hcur, hL, hR], fun u hu => by rw [hcur] at hu; simp at hu; subst hu; exact Or.inr hpa⟩
          · have hbp : b ≤ pos := by omega
            have hL : dyadicDecompFrom level idx l pos = [⟨level, idx⟩] := by
              unfold dyadicDecompFrom; dsimp only
              simp only [show ¬(pos ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ l) by omega,
                show l ≤ idx * 2 ^ level ∧ (idx + 1) * 2 ^ level ≤ pos from ⟨hfull.1, hbp⟩, and_self, ↓reduceIte]
            have hR : dyadicDecompFrom level idx pos r = [] := by
              unfold dyadicDecompFrom; dsimp only
              simp only [show r ≤ idx * 2 ^ level ∨ (idx + 1) * 2 ^ level ≤ pos from Or.inr hbp, ↓reduceIte]
            refine ⟨by simp [hcur, hL, hR], fun u hu => by rw [hcur] at hu; simp at hu; subst hu; exact Or.inl hbp⟩
      · cases level with
        | zero =>
          -- Impossible since `a < r`, `l < b`, `b = a + 1`, and `¬ (l ≤ a ∧ b ≤ r)`
          exfalso
          simp only [a, b, pow_zero, mul_one] at hout hfull
          omega
        | succ d =>
          have hpow : 0 < 2 ^ d := by positivity
          have hL_eq : 2 * idx * 2 ^ d = a := by dsimp [a]; rw [pow_succ]; ring
          have hM_eq : (2 * idx + 1) * 2 ^ d = a + 2 ^ d := by dsimp [a]; rw [pow_succ]; ring
          have hR_eq : (2 * idx + 1 + 1) * 2 ^ d = b := by dsimp [b]; rw [pow_succ]; ring
          have hMb : (2 * idx + 1) * 2 ^ d + 2 ^ d = b := by dsimp [b]; rw [pow_succ]; ring
          have hcur : dyadicDecompFrom (d + 1) idx l r =
              dyadicDecompFrom d (2 * idx) l r ++ dyadicDecompFrom d (2 * idx + 1) l r := by
            conv_lhs => unfold dyadicDecompFrom
            dsimp only
            simp only [show ¬(r ≤ idx * 2 ^ (d + 1) ∨ (idx + 1) * 2 ^ (d + 1) ≤ l) from hout,
              show ¬(l ≤ idx * 2 ^ (d + 1) ∧ (idx + 1) * 2 ^ (d + 1) ≤ r) from hfull, ↓reduceIte]
          have hcurL : dyadicDecompFrom (d + 1) idx l pos =
              dyadicDecompFrom d (2 * idx) l pos ++ dyadicDecompFrom d (2 * idx + 1) l pos := by
            conv_lhs => unfold dyadicDecompFrom
            dsimp only
            by_cases hc1 : pos ≤ a ∨ b ≤ l
            · have h1 : dyadicDecompFrom d (2 * idx) l pos = [] := by
                unfold dyadicDecompFrom; dsimp only
                simp only [show pos ≤ 2 * idx * 2 ^ d ∨ (2 * idx + 1) * 2 ^ d ≤ l by omega, ↓reduceIte]
              have h2 : dyadicDecompFrom d (2 * idx + 1) l pos = [] := by
                unfold dyadicDecompFrom; dsimp only
                simp only [show pos ≤ (2 * idx + 1) * 2 ^ d ∨ (2 * idx + 1 + 1) * 2 ^ d ≤ l by omega, ↓reduceIte]
              simp only [show pos ≤ idx * 2 ^ (d + 1) ∨ (idx + 1) * 2 ^ (d + 1) ≤ l from hc1, ↓reduceIte, h1, h2]
              rfl
            · simp only [show ¬(pos ≤ idx * 2 ^ (d + 1) ∨ (idx + 1) * 2 ^ (d + 1) ≤ l) from hc1,
                show ¬(l ≤ idx * 2 ^ (d + 1) ∧ (idx + 1) * 2 ^ (d + 1) ≤ pos) by omega, ↓reduceIte]
          have hcurR : dyadicDecompFrom (d + 1) idx pos r =
              dyadicDecompFrom d (2 * idx) pos r ++ dyadicDecompFrom d (2 * idx + 1) pos r := by
            conv_lhs => unfold dyadicDecompFrom
            dsimp only
            by_cases hc1 : r ≤ a ∨ b ≤ pos
            · have h1 : dyadicDecompFrom d (2 * idx) pos r = [] := by
                unfold dyadicDecompFrom; dsimp only
                simp only [show r ≤ 2 * idx * 2 ^ d ∨ (2 * idx + 1) * 2 ^ d ≤ pos by omega, ↓reduceIte]
              have h2 : dyadicDecompFrom d (2 * idx + 1) pos r = [] := by
                unfold dyadicDecompFrom; dsimp only
                simp only [show r ≤ (2 * idx + 1) * 2 ^ d ∨ (2 * idx + 1 + 1) * 2 ^ d ≤ pos by omega, ↓reduceIte]
              simp only [show r ≤ idx * 2 ^ (d + 1) ∨ (idx + 1) * 2 ^ (d + 1) ≤ pos from hc1, ↓reduceIte, h1, h2]
              rfl
            · simp only [show ¬(r ≤ idx * 2 ^ (d + 1) ∨ (idx + 1) * 2 ^ (d + 1) ≤ pos) from hc1,
                show ¬(pos ≤ idx * 2 ^ (d + 1) ∧ (idx + 1) * 2 ^ (d + 1) ≤ r) by omega, ↓reduceIte]
          have ihL := dyadicDecompFrom_split d (2 * idx) l r pos hlp hpr
          have ihR := dyadicDecompFrom_split d (2 * idx + 1) l r pos hlp hpr
          rcases ihL with ⟨hL_eq, hL_no⟩ | ⟨u, hu, hstr1, hstr2, hstL, hstR, hmL, hmR⟩
          · rcases ihR with ⟨hR_eq, hR_no⟩ | ⟨u, hu, hstr1, hstr2, hstL, hstR, hmL, hmR⟩
            · left
              -- Note: in `hL_eq`, every node of `left` is `≤ mid`; in `hR_eq`, every node of `right` is `≥ mid`.
              -- If `pos ≤ mid`, then `dyadicDecompFrom d (2*idx+1) l pos = []`!
              -- If `mid ≤ pos`, then `dyadicDecompFrom d (2*idx) pos r = []`!
              set mid := (2 * idx + 1) * 2 ^ d
              refine ⟨?_, fun u hu => by
                rw [hcur] at hu
                rcases List.mem_append.mp hu with h | h
                · exact hL_no u h
                · exact hR_no u h⟩
              by_cases hpm : pos ≤ mid
              · have hnil : dyadicDecompFrom d (2 * idx + 1) l pos = [] := by
                  unfold dyadicDecompFrom; dsimp only; rw [if_pos (Or.inl hpm)]
                rw [hcur, hcurL, hcurR, hnil, List.append_nil, hL_eq, hR_eq, hnil, List.nil_append, List.append_assoc]
              · have hnil : dyadicDecompFrom d (2 * idx) pos r = [] := by
                  unfold dyadicDecompFrom; dsimp only; rw [if_pos (Or.inr (by omega))]
                rw [hcur, hcurL, hcurR, hnil, List.nil_append, hL_eq, hR_eq, hnil, List.append_nil, List.append_assoc]
            · right
              refine ⟨u, by rw [hcur]; exact List.mem_append_right _ hu, hstr1, hstr2, hstL, hstR, ?_, ?_⟩
              · intro v hv
                rw [hcurL] at hv
                rcases List.mem_append.mp hv with hvL | hvR
                · left; rw [hcur, hL_eq]; exact List.mem_append_left _ (List.mem_append_left _ hvL)
                · rcases hmL v hvR with h1 | h2
                  · left; rw [hcur]; exact List.mem_append_right _ h1
                  · exact Or.inr h2
              · intro v hv
                rw [hcurR] at hv
                rcases List.mem_append.mp hv with hvL | hvR
                · left; rw [hcur, hL_eq]; exact List.mem_append_left _ (List.mem_append_right _ hvL)
                · rcases hmR v hvR with h1 | h2
                  · left; rw [hcur]; exact List.mem_append_right _ h1
                  · exact Or.inr h2
          · -- Left child has straddling node `u` (so `pos < mid`, hence right child has no straddling node)
            have hmid : pos < (2 * idx + 1) * 2 ^ d := by
              have hb := (dyadicDecompFrom_bounds d (2 * idx) l r u hu).2.2.2.2.2
              omega
            have hRnil : dyadicDecompFrom d (2 * idx + 1) l pos = [] := by
              unfold dyadicDecompFrom; dsimp only; rw [if_pos (Or.inl (le_of_lt hmid))]
            have hReq : dyadicDecompFrom d (2 * idx + 1) pos r = dyadicDecompFrom d (2 * idx + 1) l r := by
              rcases ihR with ⟨heq, _⟩ | ⟨u', hu', h1', _, _⟩
              · rw [heq, hRnil, List.nil_append]
              · exfalso
                have ha' := (dyadicDecompFrom_bounds d (2 * idx + 1) l r u' hu').2.2.2.2.1
                omega
            right
            refine ⟨u, by rw [hcur]; exact List.mem_append_left _ hu, hstr1, hstr2, hstL, hstR, ?_, ?_⟩
            · intro v hv
              rw [hcurL, hRnil, List.append_nil] at hv
              rcases hmL v hv with h1 | h2
              · left; rw [hcur]; exact List.mem_append_left _ h1
              · exact Or.inr h2
            · intro v hv
              rw [hcurR, hReq] at hv
              rcases List.mem_append.mp hv with hvL | hvR
              · rcases hmR v hvL with h1 | h2
                · left; rw [hcur]; exact List.mem_append_left _ h1
                · exact Or.inr h2
              · left; rw [hcur]; exact List.mem_append_right _ hvR

/-- State of the dyadic split--findmin data structure on `k ≥ 1` records (Lemma 3.10). -/
structure DyadicState (k : ℕ) (hk : 1 ≤ k) where
  keys : Fin k → WithTop ℝ
  cuts : Finset ℕ
  nodeOf : Fin k → DyadicNode
  nodeMin : DyadicNode → KeyEntry k
  nodeOwner : DyadicNode → ℕ
  descHi : ℕ → ℕ
  descNodes : ℕ → List DyadicNode
  descMin : ℕ → KeyEntry k

/-- Invariant of the dyadic representation for `(keys, cuts)`. -/
def DyadicValid {k : ℕ} {hk : 1 ≤ k} (st : DyadicState k hk)
    (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ) : Prop :=
  let h := Nat.clog 2 k
  st.keys = keys ∧
  st.cuts = cuts ∧
  (∀ i : Fin k,
    let lo := intervalLo cuts i.val
    let hi := intervalHi k cuts i.val i.isLt
    st.nodeOf i ∈ dyadicDecomp h lo hi ∧
    (st.nodeOf i).lo ≤ i.val ∧ i.val < (st.nodeOf i).hi ∧
    st.nodeOwner (st.nodeOf i) = lo ∧
    st.descHi lo = hi ∧
    st.descNodes lo = dyadicDecomp h lo hi ∧
    st.descMin lo = specFindMin keys cuts i) ∧
  (∀ i : Fin k,
    let lo := intervalLo cuts i.val
    let hi := intervalHi k cuts i.val i.isLt
    ∀ u ∈ dyadicDecomp h lo hi,
      st.nodeOwner u = lo ∧
      ∃ (hlo : u.lo < u.hi) (hhi : u.hi ≤ k), st.nodeMin u = rangeMin keys u.lo u.hi hlo hhi)

/-- Potential function `Φ(st) = ∑ i : Fin k, (st.nodeOf i).level` (Lemma 3.10). -/
def dyadicPotential {k : ℕ} {hk : 1 ≤ k} (st : DyadicState k hk) : ℕ :=
  ∑ i : Fin k, (st.nodeOf i).level

/-- Remaining amortized budget of a dyadic state. -/
def dyadicRemCost {k : ℕ} {hk : 1 ≤ k} (st : DyadicState k hk) : ℕ :=
  let h := Nat.clog 2 k
  20 * (2 * h + 2) * (k - 1 - st.cuts.card) + 8 * dyadicPotential st

/-- Pick the unique maximal dyadic node covering `i` in `[lo, hi)`. -/
private noncomputable def pickNode {k : ℕ} (h lo hi : ℕ) (i : Fin k)
    (hlo : lo ≤ i.val) (hhi : i.val < hi) (hk : hi ≤ 2 ^ h) :
    { u : DyadicNode // u ∈ dyadicDecomp h lo hi ∧ u.lo ≤ i.val ∧ i.val < u.hi } :=
  have hex := dyadicDecompFrom_cover h 0 lo hi i.val hlo hhi (by simp) (by simpa using lt_of_lt_of_le hhi hk)
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- Initialize the dyadic representation on `k ≥ 1` records (`O(k)` ops). -/
noncomputable def dyadicInit {k : ℕ} (hk : 1 ≤ k) (keys : Fin k → WithTop ℝ) :
    Comp (DyadicState k hk) :=
  let h := Nat.clog 2 k
  have hkpow : k ≤ 2 ^ h := Nat.le_pow_clog (by norm_num) k
  let nodes := dyadicDecomp h 0 k
  let nodeOf : Fin k → DyadicNode := fun i =>
    (pickNode h 0 k i (Nat.zero_le _) i.isLt hkpow).val
  let defaultEntry : KeyEntry k := ⟨keys ⟨0, by omega⟩, ⟨0, by omega⟩⟩
  let nodeMin : DyadicNode → KeyEntry k := fun u =>
    if h1 : u.lo < u.hi ∧ u.hi ≤ k then rangeMin keys u.lo u.hi h1.1 h1.2 else defaultEntry
  let minAll := rangeMin keys 0 k (by omega) (le_refl k)
  Comp.emitN .arrayWrite (8 * k + 10 * (2 * h + 1)) {
    keys := keys
    cuts := ∅
    nodeOf := nodeOf
    nodeMin := nodeMin
    nodeOwner := fun _ => 0
    descHi := fun _ => k
    descNodes := fun _ => nodes
    descMin := fun _ => minAll
  }

/-- `O(1)` minimum query on the dyadic representation (3 `arrayRead` ops). -/
def dyadicFindMin {k : ℕ} {hk : 1 ≤ k} (st : DyadicState k hk) (i : Fin k) :
    Comp (KeyEntry k) :=
  Comp.bind (Comp.emit .arrayRead (st.nodeOf i)) fun u =>
  Comp.bind (Comp.emit .arrayRead (st.nodeOwner u)) fun d =>
  Comp.emit .arrayRead (st.descMin d)

/-- `O(1)` descriptor lookup on the dyadic representation (2 `arrayRead` ops). -/
def dyadicDescId {k : ℕ} {hk : 1 ≤ k} (st : DyadicState k hk) (i : Fin k) : Comp ℕ :=
  Comp.bind (Comp.emit .arrayRead (st.nodeOf i)) fun u =>
  Comp.emit .arrayRead (st.nodeOwner u)

/-- `O(1)` key decrease on the dyadic representation (15 ops). -/
noncomputable def dyadicDecrease {k : ℕ} {hk : 1 ≤ k} (st : DyadicState k hk)
    (i : Fin k) (val : WithTop ℝ) : Comp (DyadicState k hk) :=
  Comp.bind (Comp.emit .arrayRead (st.keys i)) fun oldK =>
  Comp.bind (KeyEntry.compWithTopMin oldK val) fun newK =>
  Comp.bind (Comp.emit .arrayWrite (Function.update st.keys i newK)) fun keys' =>
  Comp.bind (Comp.emit .arrayRead (st.nodeOf i)) fun u =>
  Comp.bind (Comp.emit .arrayRead (st.nodeMin u)) fun oldNM =>
  Comp.bind (KeyEntry.compMin oldNM ⟨val, i⟩) fun newNM =>
  Comp.bind (Comp.emit .arrayRead (st.nodeOwner u)) fun d =>
  Comp.bind (Comp.emit .arrayRead (st.descMin d)) fun oldDM =>
  Comp.bind (KeyEntry.compMin oldDM ⟨val, i⟩) fun newDM =>
  Comp.emit .arrayWrite {
    st with
    keys := keys'
    nodeMin := Function.update st.nodeMin u newNM
    descMin := Function.update st.descMin d newDM
  }

/-- Read an old active-node minimum, or initialize a newly exposed node by an
actual comparison scan. A node is active exactly when its first record points
to it; no scan of the old node list is used for this test. -/
noncomputable def refreshSplitNode {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (node : DyadicNode) : Comp (KeyEntry k) :=
  Comp.bind (Comp.emit .wordCmp (decide (node.hi≤k))) fun _ =>
    if hu : node.hi≤k then
      let index : Fin k := ⟨node.lo,lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hu⟩
      Comp.bind (Comp.emit .arrayRead (st.nodeOf index)) fun previous =>
      Comp.bind (Comp.emit .wordCmp (decide (previous=node))) fun cached =>
        if cached then Comp.emit .arrayRead (st.nodeMin node)
        else scanRangeMinimum st.keys node.lo node.hi (DyadicNode.lo_lt_hi node) hu
    else Comp.emit .arrayRead (st.nodeMin node)

noncomputable def splitNodeScanWidth {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (node : DyadicNode) : ℕ :=
  if hu : node.hi≤k then
    if st.nodeOf ⟨node.lo,lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hu⟩=node then 0
    else node.hi-node.lo
  else 0

theorem refreshSplitNode_cost {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (node : DyadicNode) :
    (refreshSplitNode st node).cost ≤ 4+6*splitNodeScanWidth st node := by
  unfold refreshSplitNode splitNodeScanWidth
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  by_cases hu : node.hi≤k
  · simp only [hu,↓reduceDIte,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    by_cases hc : st.nodeOf ⟨node.lo,lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hu⟩=node
    · simp [hc]
    · have h:=scanRangeMinimum_cost st.keys node.lo node.hi (DyadicNode.lo_lt_hi node) hu
      simp only [hc,decide_false,Bool.false_eq_true,↓reduceIte]
      omega
  · simp [hu]

theorem refreshSplitNode_val {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (hvalid : DyadicValid st st.keys st.cuts) (node : DyadicNode) (hu : node.hi≤k) :
    (refreshSplitNode st node).val=rangeMin st.keys node.lo node.hi (DyadicNode.lo_lt_hi node) hu := by
  simp only [refreshSplitNode,Comp.bind_val',Comp.emit_val,hu,↓reduceDIte]
  let index : Fin k:=⟨node.lo,lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hu⟩
  by_cases hc : st.nodeOf index=node
  · simp only [show st.nodeOf ⟨node.lo,lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hu⟩=node from hc,
      decide_true,↓reduceIte,Comp.emit_val]
    have hm:node∈dyadicDecomp (Nat.clog 2 k) (intervalLo st.cuts index.val)
      (intervalHi k st.cuts index.val index.isLt) := hc ▸ (hvalid.2.2.1 index).1
    obtain ⟨_,hn,hk,he⟩:=hvalid.2.2.2 index node hm
    exact he
  · simp only [show ¬ st.nodeOf ⟨node.lo,lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hu⟩=node from hc,
      decide_false,Bool.false_eq_true,↓reduceIte,scanRangeMinimum_val]

noncomputable def storeSplitNodeMinima {k : ℕ} {hk : 1≤k} (st : DyadicState k hk) :
    List DyadicNode → (DyadicNode→KeyEntry k) → Comp (DyadicNode→KeyEntry k)
  | [], cache => Comp.pure cache
  | node::rest, cache => Comp.bind (refreshSplitNode st node) fun value =>
      Comp.bind (Comp.emit .arrayWrite (Function.update cache node value)) fun next =>
        storeSplitNodeMinima st rest next

theorem storeSplitNodeMinima_val {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (nodes : List DyadicNode) (cache : DyadicNode→KeyEntry k) (node : DyadicNode) :
    (storeSplitNodeMinima st nodes cache).val node=
      if node∈nodes then (refreshSplitNode st node).val else cache node := by
  induction nodes generalizing cache with
  | nil => simp [storeSplitNodeMinima]
  | cons n rest ih =>
    simp only [storeSplitNodeMinima,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm:node∈rest
    · simp [hm]
    · by_cases he:node=n
      · subst n; simp [hm,Function.update_self]
      · simp [hm,he,Function.update_of_ne he]

theorem storeSplitNodeMinima_cost {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (nodes : List DyadicNode) (cache : DyadicNode→KeyEntry k) :
    (storeSplitNodeMinima st nodes cache).cost≤
      5*nodes.length+6*(nodes.map (splitNodeScanWidth st)).sum := by
  induction nodes generalizing cache with
  | nil => simp [storeSplitNodeMinima]
  | cons n rest ih =>
    have h:=refreshSplitNode_cost st n
    have hr:=ih (Function.update cache n (refreshSplitNode st n).val)
    simp only [storeSplitNodeMinima,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- Helper for `dyadicSplit` parameterized by the looked-up interval bounds `(lo, hi)`
and node list `oldNodes`. -/
private noncomputable def dyadicSplitWith {k : ℕ} {hk : 1 ≤ k} (st : DyadicState k hk) (pos : Fin k)
    (lo hi : ℕ) (oldNodes : List DyadicNode) : Comp (DyadicState k hk) :=
  let h := Nat.clog 2 k
  let straddling? := oldNodes.find? (fun u => decide (u.lo < pos.val ∧ pos.val < u.hi))
  let rescanCount := match straddling? with
    | none => 0
    | some u => u.hi - u.lo
  let cuts' := insert pos.val st.cuts
  let leftNodes := dyadicDecomp h lo pos.val
  let rightNodes := dyadicDecomp h pos.val hi
  let nodeOf' : Fin k → DyadicNode := fun j =>
    match straddling? with
    | none => st.nodeOf j
    | some u =>
      if hju : u.lo ≤ j.val ∧ j.val < u.hi then
        if hjp : j.val < pos.val then
          if h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h then
            (pickNode h lo pos.val j h1.1 hjp h1.2).val
          else st.nodeOf j
        else
          if h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h then
            (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val
          else st.nodeOf j
      else st.nodeOf j
  let defaultEntry : KeyEntry k := ⟨st.keys ⟨0, by omega⟩, ⟨0, by omega⟩⟩
  let nodeMin' : DyadicNode → KeyEntry k := fun u =>
    if u ∈ leftNodes ∨ u ∈ rightNodes then
      if h1 : u.lo < u.hi ∧ u.hi ≤ k then rangeMin st.keys u.lo u.hi h1.1 h1.2 else defaultEntry
    else st.nodeMin u
  let nodeOwner' : DyadicNode → ℕ := fun u =>
    if u ∈ leftNodes then lo
    else if u ∈ rightNodes then pos.val
    else st.nodeOwner u
  let minLeft := if h1 : lo < pos.val ∧ pos.val ≤ k then rangeMin st.keys lo pos.val h1.1 h1.2 else defaultEntry
  let minRight := if h2 : pos.val < hi ∧ hi ≤ k then rangeMin st.keys pos.val hi h2.1 h2.2 else defaultEntry
  let descHi' := Function.update (Function.update st.descHi lo pos.val) pos.val hi
  let descNodes' := Function.update (Function.update st.descNodes lo leftNodes) pos.val rightNodes
  let descMin' := Function.update (Function.update st.descMin lo minLeft) pos.val minRight
  -- Explicit operation cost: scanning oldNodes + splicing + scanning leftNodes/rightNodes (`≤ 20 * (2*h + 2)`)
  -- plus rescanning elements of the straddling node (`8 * rescanCount`)
  Comp.emitN .arrayWrite (20 * (2 * h + 2) + 8 * rescanCount) {
    keys := st.keys
    cuts := cuts'
    nodeOf := nodeOf'
    nodeMin := nodeMin'
    nodeOwner := nodeOwner'
    descHi := descHi'
    descNodes := descNodes'
    descMin := descMin'
  }

/-- Split the live interval containing `pos` at boundary `pos` in the dyadic
representation (Lemma 3.10): rescans only the elements of the unique straddling
node (if any) and scans the two new ordered node lists of length `≤ 2 * h + 1`. -/
noncomputable def dyadicSplit {k : ℕ} {hk : 1 ≤ k} (st : DyadicState k hk) (pos : Fin k) :
    Comp (DyadicState k hk) :=
  let lo := st.nodeOwner (st.nodeOf pos)
  dyadicSplitWith st pos lo (st.descHi lo) (st.descNodes lo)

private def dyadicOverlap (node : DyadicNode) (a b : ℕ) : ℕ :=
  min node.hi b-max node.lo a

private theorem dyadicDecompFrom_overlap_sum_le (level idx lo hi a b : ℕ) :
    ((dyadicDecompFrom level idx lo hi).map (fun u=>dyadicOverlap u a b)).sum≤
      min ((idx+1)*2^level) b-max (idx*2^level) a := by
  induction level generalizing idx with
  | zero =>
    unfold dyadicDecompFrom
    dsimp only
    split_ifs <;> simp [dyadicOverlap,DyadicNode.lo,DyadicNode.hi]
  | succ d ih =>
    unfold dyadicDecompFrom
    dsimp only
    split_ifs with hout hfull
    · simp
    · simp [dyadicOverlap,DyadicNode.lo,DyadicNode.hi]
    · simp only [List.map_append,List.sum_append]
      have hl:=ih (2*idx)
      have hr:=ih (2*idx+1)
      have ha:2*idx*2^d=idx*2^(d+1) := by rw [pow_succ]; ring
      have hb:(2*idx+1+1)*2^d=(idx+1)*2^(d+1) := by rw [pow_succ]; ring
      have ham:2*idx*2^d≤(2*idx+1)*2^d := Nat.mul_le_mul_right _ (by omega)
      have hmb:(2*idx+1)*2^d≤(2*idx+1+1)*2^d := Nat.mul_le_mul_right _ (by omega)
      rw [ha] at hl ham
      rw [hb] at hr hmb
      omega

private theorem dyadicDecomp_overlap_sum_le (h lo hi a b : ℕ) :
    ((dyadicDecomp h lo hi).map (fun u=>dyadicOverlap u a b)).sum≤b-a := by
  have hh:=dyadicDecompFrom_overlap_sum_le h 0 lo hi a b
  change ((dyadicDecomp h lo hi).map (fun u=>dyadicOverlap u a b)).sum≤_ at hh
  omega

private theorem splitNodeScanWidth_old {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (hvalid : DyadicValid st st.keys st.cuts) (pos : Fin k) (node : DyadicNode)
    (hnode : node∈dyadicDecomp (Nat.clog 2 k) (intervalLo st.cuts pos.val)
      (intervalHi k st.cuts pos.val pos.isLt)) : splitNodeScanWidth st node=0 := by
  have hb:=dyadicDecompFrom_bounds (Nat.clog 2 k) 0 _ _ node hnode
  have hu:node.hi≤k := hb.2.2.1.trans (intervalHi_le k st.cuts pos.val pos.isLt)
  let index:Fin k:=⟨node.lo,lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hu⟩
  have hi:=interval_eq_of_mem pos.isLt index.isLt hb.1
    (lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hb.2.2.1)
  have hp:st.nodeOf index=node := by
    have hs:=hvalid.2.2.1 index
    have hm:=hs.1
    rw [hi.1,hi.2] at hm
    exact dyadicDecompFrom_unique (Nat.clog 2 k) 0 _ _ (st.nodeOf index) node index.val
      hm hnode hs.2.1 hs.2.2.1 (by exact le_rfl) (DyadicNode.lo_lt_hi node)
  simp only [splitNodeScanWidth,hu,↓reduceDIte]
  simp only [show st.nodeOf ⟨node.lo,lt_of_lt_of_le (DyadicNode.lo_lt_hi node) hu⟩=node from hp,
    ↓reduceIte]

private theorem splitNodeScanWidth_le_overlap {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (node : DyadicNode) (a b : ℕ)
    (hzero_or : splitNodeScanWidth st node=0 ∨ (a≤node.lo ∧ node.hi≤b)) :
    splitNodeScanWidth st node≤dyadicOverlap node a b := by
  rcases hzero_or with hz | ⟨ha,hb⟩
  · rw [hz]; exact Nat.zero_le _
  · unfold dyadicOverlap splitNodeScanWidth
    simp only [min_eq_left hb,max_eq_left ha]
    split_ifs <;> omega

private theorem splitNodeScanWidths_total_le {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (hvalid : DyadicValid st st.keys st.cuts) (pos : Fin k)
    (hpos0:0<pos.val) (hposnot:pos.val∉st.cuts) :
    let lo:=intervalLo st.cuts pos.val
    let hi:=intervalHi k st.cuts pos.val pos.isLt
    let nodes:=dyadicDecomp (Nat.clog 2 k) lo pos.val++dyadicDecomp (Nat.clog 2 k) pos.val hi
    (nodes.map (splitNodeScanWidth st)).sum≤
      match (dyadicDecomp (Nat.clog 2 k) lo hi).find?
        (fun u=>decide (u.lo<pos.val ∧ pos.val<u.hi)) with
      | none=>0
      | some u=>u.hi-u.lo := by
  dsimp only
  let h:=Nat.clog 2 k
  let lo:=intervalLo st.cuts pos.val
  let hi:=intervalHi k st.cuts pos.val pos.isLt
  have hc:=interval_insert_cases hpos0 pos.isLt hposnot
  have hs:=dyadicDecompFrom_split h 0 lo hi pos.val hc.1 hc.2.1
  cases hfind:(dyadicDecomp h lo hi).find? (fun u=>decide (u.lo<pos.val ∧ pos.val<u.hi)) with
  | none =>
    have hall:∀ n∈dyadicDecomp h lo pos.val++dyadicDecomp h pos.val hi,
        n∈dyadicDecomp h lo hi := by
      rcases hs with ⟨heq,_⟩ | ⟨u,hu,hu1,hu2,_⟩
      · change dyadicDecomp h lo hi=dyadicDecomp h lo pos.val++dyadicDecomp h pos.val hi at heq
        rw [← heq]; exact fun _ hn=>hn
      · have hnot:=List.find?_eq_none.mp hfind u hu
        simp [hu1,hu2] at hnot
    simp only [List.map_append,List.sum_append]
    have hz:∀ nodes:List DyadicNode, (∀ n∈nodes,n∈dyadicDecomp h lo hi)→
        (nodes.map (splitNodeScanWidth st)).sum=0 := by
      intro nodes hn
      apply List.sum_eq_zero
      intro value hv
      obtain ⟨node,hm,rfl⟩:=List.mem_map.mp hv
      exact splitNodeScanWidth_old st hvalid pos node (hn node hm)
    rw [hz _ (fun n hn=>hall n (List.mem_append_left _ hn)),
      hz _ (fun n hn=>hall n (List.mem_append_right _ hn))]
  | some u =>
    have hu:=List.mem_of_find?_eq_some hfind
    have hpred:=List.find?_some hfind
    have hup : u.lo<pos.val ∧ pos.val<u.hi := of_decide_eq_true hpred
    have hreplace: (∀ n∈dyadicDecomp h lo pos.val,
        n∈dyadicDecomp h lo hi ∨ (u.lo≤n.lo ∧ n.hi≤pos.val)) ∧
        (∀ n∈dyadicDecomp h pos.val hi,
        n∈dyadicDecomp h lo hi ∨ (pos.val≤n.lo ∧ n.hi≤u.hi)) := by
      rcases hs with ⟨_,hn⟩ | ⟨v,hv,hv1,hv2,_,_,hl,hr⟩
      · rcases hn u hu with hh | hh <;> omega
      · have he:u=v := dyadicDecompFrom_unique h 0 lo hi u v pos.val hu hv
          (by omega) (by omega) (by omega) (by omega)
        subst v
        constructor
        · intro n hn
          rcases hl n hn with hold | hnew
          · exact Or.inl hold
          · have hb:=dyadicDecompFrom_bounds u.level u.idx u.lo pos.val n hnew
            exact Or.inr ⟨hb.1,hb.2.2.1⟩
        · intro n hn
          rcases hr n hn with hold | hnew
          · exact Or.inl hold
          · have hb:=dyadicDecompFrom_bounds u.level u.idx pos.val u.hi n hnew
            exact Or.inr ⟨hb.1,hb.2.2.1⟩
    have hl:( (dyadicDecomp h lo pos.val).map (splitNodeScanWidth st)).sum≤pos.val-u.lo := by
      apply le_trans _ (dyadicDecomp_overlap_sum_le h lo pos.val u.lo pos.val)
      apply List.sum_le_sum
      intro n hn
      apply splitNodeScanWidth_le_overlap st n u.lo pos.val
      rcases hreplace.1 n hn with hold | hnew
      · exact Or.inl (splitNodeScanWidth_old st hvalid pos n hold)
      · exact Or.inr hnew
    have hr:((dyadicDecomp h pos.val hi).map (splitNodeScanWidth st)).sum≤u.hi-pos.val := by
      apply le_trans _ (dyadicDecomp_overlap_sum_le h pos.val hi pos.val u.hi)
      apply List.sum_le_sum
      intro n hn
      apply splitNodeScanWidth_le_overlap st n pos.val u.hi
      rcases hreplace.2 n hn with hold | hnew
      · exact Or.inl (splitNodeScanWidth_old st hvalid pos n hold)
      · exact Or.inr hnew
    simp only [List.map_append,List.sum_append]
    dsimp only [h,lo,hi] at hl hr ⊢
    omega

/-- The split's minimum fields are produced by member scans of exposed nodes
and scans of cached node minima. Layout fields retain the dyadic cut layout. -/
noncomputable def storedDyadicSplit {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (pos : Fin k) : Comp (DyadicState k hk) :=
  let h:=Nat.clog 2 k
  let lo:=st.nodeOwner (st.nodeOf pos)
  let hi:=st.descHi lo
  let oldNodes:=st.descNodes lo
  let straddling? := oldNodes.find? (fun u=>decide (u.lo<pos.val ∧ pos.val<u.hi))
  let leftNodes:=dyadicDecomp h lo pos.val
  let rightNodes:=dyadicDecomp h pos.val hi
  let nodeOf' : Fin k→DyadicNode := fun j =>
    match straddling? with
    | none => st.nodeOf j
    | some u =>
      if hju:u.lo≤j.val ∧ j.val<u.hi then
        if hjp:j.val<pos.val then
          if h1:lo≤j.val ∧ pos.val≤2^h then (pickNode h lo pos.val j h1.1 hjp h1.2).val
          else st.nodeOf j
        else
          if h2:pos.val≤j.val ∧ j.val<hi ∧ hi≤2^h then
            (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val
          else st.nodeOf j
      else st.nodeOf j
  let nodeOwner' : DyadicNode→ℕ:=fun u=>
    if u∈leftNodes then lo else if u∈rightNodes then pos.val else st.nodeOwner u
  let leftIndex:Fin k:=if hl:lo<k then ⟨lo,hl⟩ else ⟨0,by omega⟩
  Comp.bind (storeSplitNodeMinima st (leftNodes++rightNodes) st.nodeMin) fun cache =>
  Comp.bind (Comp.emit .arrayRead (st.keys leftIndex)) fun firstLeft =>
  Comp.bind (scanCachedNodeMinima cache leftNodes ⟨firstLeft,leftIndex⟩) fun leftMin =>
  Comp.bind (Comp.emit .arrayRead (st.keys pos)) fun firstRight =>
  Comp.bind (scanCachedNodeMinima cache rightNodes ⟨firstRight,pos⟩) fun rightMin =>
  Comp.emit .arrayWrite
    {keys:=st.keys,cuts:=insert pos.val st.cuts,nodeOf:=nodeOf',nodeMin:=cache,nodeOwner:=nodeOwner',
     descHi:=Function.update (Function.update st.descHi lo pos.val) pos.val hi,
     descNodes:=Function.update (Function.update st.descNodes lo leftNodes) pos.val rightNodes,
     descMin:=Function.update (Function.update st.descMin lo leftMin) pos.val rightMin}

theorem storedDyadicSplit_scan_cost {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (pos : Fin k) :
    let lo:=st.nodeOwner (st.nodeOf pos)
    let hi:=st.descHi lo
    let nodes:=dyadicDecomp (Nat.clog 2 k) lo pos.val++dyadicDecomp (Nat.clog 2 k) pos.val hi
    (storedDyadicSplit st pos).cost≤10*nodes.length+6*(nodes.map (splitNodeScanWidth st)).sum+3 := by
  dsimp only
  let lo:=st.nodeOwner (st.nodeOf pos)
  let hi:=st.descHi lo
  let left:=dyadicDecomp (Nat.clog 2 k) lo pos.val
  let right:=dyadicDecomp (Nat.clog 2 k) pos.val hi
  let cache:=(storeSplitNodeMinima st (left++right) st.nodeMin).val
  let index:Fin k:=if hl:lo<k then ⟨lo,hl⟩ else ⟨0,by omega⟩
  have hs:=storeSplitNodeMinima_cost st (left++right) st.nodeMin
  have hl:=scanCachedNodeMinima_cost cache left ⟨st.keys index,index⟩
  have hr:=scanCachedNodeMinima_cost cache right ⟨st.keys pos,pos⟩
  unfold storedDyadicSplit
  simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,List.length_append]
  change (storeSplitNodeMinima st (left++right) st.nodeMin).cost+(1+
    ((scanCachedNodeMinima cache left ⟨st.keys index,index⟩).cost+(1+
    ((scanCachedNodeMinima cache right ⟨st.keys pos,pos⟩).cost+1))))≤
    10*(left.length+right.length)+6*((left++right).map (splitNodeScanWidth st)).sum+3
  simp only [List.length_append] at hs
  omega

/-- Active cache entries agree with the semantic interval minima. Other entries
are preserved, so no values for unused nodes have to be initialized. -/
private theorem storedSplitCache_spec {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (hv:DyadicValid st st.keys st.cuts) (h lo pos hi : ℕ)
    (hleft:pos≤k) (hright:hi≤k) :
    (storeSplitNodeMinima st (dyadicDecomp h lo pos++dyadicDecomp h pos hi) st.nodeMin).val=
      fun u=>if u∈dyadicDecomp h lo pos ∨ u∈dyadicDecomp h pos hi then
        if hu:u.lo<u.hi ∧ u.hi≤k then rangeMin st.keys u.lo u.hi hu.1 hu.2
        else ⟨st.keys ⟨0,by omega⟩,⟨0,by omega⟩⟩
      else st.nodeMin u := by
  funext u
  rw [storeSplitNodeMinima_val]
  by_cases hm:u∈dyadicDecomp h lo pos++dyadicDecomp h pos hi
  · have hum:u.lo<u.hi ∧ u.hi≤k := by
      rcases List.mem_append.mp hm with hl | hr
      · have hb:=dyadicDecompFrom_bounds h 0 lo pos u hl
        exact ⟨hb.2.1,hb.2.2.1.trans hleft⟩
      · have hb:=dyadicDecompFrom_bounds h 0 pos hi u hr
        exact ⟨hb.2.1,hb.2.2.1.trans hright⟩
    rw [if_pos hm,if_pos (List.mem_append.mp hm),dif_pos hum]
    exact refreshSplitNode_val st hv u hum.2
  · rw [if_neg hm,if_neg (fun hh=>hm (List.mem_append.mpr hh))]

private theorem pickNode_value_congr {k h lo₁ hi₁ lo₂ hi₂ : ℕ} {i : Fin k}
    {hl₁ : lo₁ ≤ i.val} {hr₁ : i.val < hi₁} {hk₁ : hi₁ ≤ 2^h}
    {hl₂ : lo₂ ≤ i.val} {hr₂ : i.val < hi₂} {hk₂ : hi₂ ≤ 2^h}
    (hl : lo₁=lo₂) (hr : hi₁=hi₂) :
    (pickNode h lo₁ hi₁ i hl₁ hr₁ hk₁).val=(pickNode h lo₂ hi₂ i hl₂ hr₂ hk₂).val := by
  cases hl
  cases hr
  rfl

/-- The comparison-driven split has exactly the old specified value on valid
states. This is a value refinement, not an extra input correctness assumption. -/
theorem storedDyadicSplit_val {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (hv:DyadicValid st st.keys st.cuts) (pos : Fin k)
    (hpos0:0<pos.val) (hposnot:pos.val∉st.cuts) :
    (storedDyadicSplit st pos).val=(dyadicSplit st pos).val := by
  let h:=Nat.clog 2 k
  let lo:=intervalLo st.cuts pos.val
  let hi:=intervalHi k st.cuts pos.val pos.isLt
  let left:=dyadicDecomp h lo pos.val
  let right:=dyadicDecomp h pos.val hi
  let cache:=(storeSplitNodeMinima st (left++right) st.nodeMin).val
  have hp:=hv.2.2.1 pos
  have hloeq:st.nodeOwner (st.nodeOf pos)=lo := hp.2.2.2.1
  have hhieq:st.descHi lo=hi := hp.2.2.2.2.1
  have hnodeseq:st.descNodes lo=dyadicDecomp h lo hi := hp.2.2.2.2.2.1
  have hcuts:=interval_insert_cases hpos0 pos.isLt hposnot
  have hlop:lo<pos.val := hcuts.1
  have hphi:pos.val<hi := hcuts.2.1
  have hhik:hi≤k := intervalHi_le k st.cuts pos.val pos.isLt
  have hlok:lo<k := hlop.trans pos.isLt
  let il:Fin k:=⟨lo,hlok⟩
  have hceq:=storedSplitCache_spec st hv h lo pos.val hi pos.isLt.le hhik
  have hc:∀ node, node∈left++right → ∀ (hn:node.lo<node.hi) (hk':node.hi≤k),
      cache node=rangeMin st.keys node.lo node.hi hn hk' := by
    intro node hm hn hk'
    change (storeSplitNodeMinima st (left++right) st.nodeMin).val node=_
    rw [storeSplitNodeMinima_val,if_pos hm]
    exact refreshSplitNode_val st hv node hk'
  have hlmin:(scanCachedNodeMinima cache left ⟨st.keys il,il⟩).val=
      rangeMin st.keys lo pos.val hlop pos.isLt.le := by
    apply scanCachedNodeMinima_range st.keys cache left ⟨st.keys il,il⟩ lo pos.val hlop pos.isLt.le
    · exact ⟨il,le_rfl,hlop,rfl⟩
    · intro node hm
      have hb:=dyadicDecompFrom_bounds h 0 lo pos.val node hm
      have hnk:=hb.2.2.1.trans pos.isLt.le
      exact ⟨hb.2.1,hnk,hc node (List.mem_append_left _ hm) hb.2.1 hnk,hb.1,hb.2.2.1⟩
    · intro j hj1 hj2
      exact dyadicDecompFrom_cover h 0 lo pos.val j.val hj1 hj2 (by simp)
        (lt_of_lt_of_le j.isLt (by simpa using (show k≤2^h from Nat.le_pow_clog (by norm_num) k)))
  have hrmin:(scanCachedNodeMinima cache right ⟨st.keys pos,pos⟩).val=
      rangeMin st.keys pos.val hi hphi hhik := by
    apply scanCachedNodeMinima_range st.keys cache right ⟨st.keys pos,pos⟩ pos.val hi hphi hhik
    · exact ⟨pos,le_rfl,hphi,rfl⟩
    · intro node hm
      have hb:=dyadicDecompFrom_bounds h 0 pos.val hi node hm
      have hnk:=hb.2.2.1.trans hhik
      exact ⟨hb.2.1,hnk,hc node (List.mem_append_right _ hm) hb.2.1 hnk,hb.1,hb.2.2.1⟩
    · intro j hj1 hj2
      exact dyadicDecompFrom_cover h 0 pos.val hi j.val hj1 hj2 (by simp)
        (lt_of_lt_of_le j.isLt (by simpa using (show k≤2^h from Nat.le_pow_clog (by norm_num) k)))
  unfold storedDyadicSplit dyadicSplit
  simp only [hloeq,hhieq,hnodeseq]
  unfold dyadicSplitWith
  simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val]
  simp only [show lo<k from hlok,↓reduceDIte]
  change ({
    keys := st.keys
    cuts := insert pos.val st.cuts
    nodeOf := _
    nodeMin := cache
    nodeOwner := _
    descHi := _
    descNodes := _
    descMin := Function.update (Function.update st.descMin lo
      (scanCachedNodeMinima cache left ⟨st.keys il,il⟩).val) pos.val
      (scanCachedNodeMinima cache right ⟨st.keys pos,pos⟩).val} : DyadicState k hk)= _
  rw [hlmin,hrmin]
  simp only [show lo<pos.val ∧ pos.val≤k from ⟨hlop,pos.isLt.le⟩,↓reduceDIte,
    show pos.val<hi ∧ hi≤k from ⟨hphi,hhik⟩]
  congr 1
  all_goals first
    | exact hceq
    | (funext j
       split <;> (try rfl)
       split_ifs <;> first
         | rfl
         | (apply pickNode_value_congr <;> first
             | rfl
             | exact hloeq
             | simpa only [hloeq] using hhieq))

/-- The executed member scans fit the same dyadic aggregate budget: newly
exposed nodes partition the single straddling node. -/
theorem storedDyadicSplit_cost_le {k : ℕ} {hk : 1≤k} (st : DyadicState k hk)
    (hv:DyadicValid st st.keys st.cuts) (pos : Fin k)
    (hpos0:0<pos.val) (hposnot:pos.val∉st.cuts) :
    (storedDyadicSplit st pos).cost≤(dyadicSplit st pos).cost := by
  let h:=Nat.clog 2 k
  let lo:=intervalLo st.cuts pos.val
  let hi:=intervalHi k st.cuts pos.val pos.isLt
  let nodes:=dyadicDecomp h lo pos.val++dyadicDecomp h pos.val hi
  have hp:=hv.2.2.1 pos
  have hloeq:st.nodeOwner (st.nodeOf pos)=lo := hp.2.2.2.1
  have hhieq:st.descHi lo=hi := hp.2.2.2.2.1
  have hnodeseq:st.descNodes lo=dyadicDecomp h lo hi := hp.2.2.2.2.2.1
  have hc:=storedDyadicSplit_scan_cost st pos
  dsimp only at hc
  rw [hloeq,hhieq] at hc
  have hnodes:nodes.length≤4*h+2 := by
    have hl:=dyadicDecompFrom_length_le h 0 lo pos.val
    have hr:=dyadicDecompFrom_length_le h 0 pos.val hi
    change (dyadicDecomp h lo pos.val).length≤2*h+1 at hl
    change (dyadicDecomp h pos.val hi).length≤2*h+1 at hr
    dsimp only [nodes]
    rw [List.length_append]
    omega
  have hw:=splitNodeScanWidths_total_le st hv pos hpos0 hposnot
  simp only [dyadicSplit,dyadicSplitWith,Comp.emitN_cost]
  rw [hloeq,hnodeseq]
  change (storedDyadicSplit st pos).cost≤20*(2*h+2)+8*
    (match (dyadicDecomp h lo hi).find? (fun u=>decide (u.lo<pos.val ∧ pos.val<u.hi)) with
      | none=>0 | some u=>u.hi-u.lo)
  change (storedDyadicSplit st pos).cost≤10*nodes.length+6*(nodes.map (splitNodeScanWidth st)).sum+3 at hc
  change (nodes.map (splitNodeScanWidth st)).sum≤_ at hw
  dsimp only [h,lo,hi] at hw ⊢
  omega

/-- Initialize just the represented maximal-node minima. Unused table entries
retain the supplied constant placeholder. -/
noncomputable def initializeNodeMinima {k : ℕ} (keys : Fin k→WithTop ℝ) :
    List DyadicNode→(DyadicNode→KeyEntry k)→Comp (DyadicNode→KeyEntry k)
  | [], cache=>Comp.pure cache
  | node::rest,cache=>
    Comp.bind (Comp.emit .wordCmp (decide (node.hi≤k))) fun _=>
      if hu:node.hi≤k then
        Comp.bind (scanRangeMinimum keys node.lo node.hi (DyadicNode.lo_lt_hi node) hu) fun entry=>
        Comp.bind (Comp.emit .arrayWrite (Function.update cache node entry)) fun next=>
          initializeNodeMinima keys rest next
      else initializeNodeMinima keys rest cache

theorem initializeNodeMinima_val {k : ℕ} (keys : Fin k→WithTop ℝ)
    (nodes : List DyadicNode) (cache : DyadicNode→KeyEntry k)
    (node : DyadicNode) (hu:node.hi≤k) (hm:node∈nodes) :
    (initializeNodeMinima keys nodes cache).val node=
      rangeMin keys node.lo node.hi (DyadicNode.lo_lt_hi node) hu := by
  induction nodes generalizing cache with
  | nil=>cases hm
  | cons n rest ih=>
    simp only [initializeNodeMinima,Comp.bind_val',Comp.emit_val]
    by_cases hn:n.hi≤k
    · simp only [hn,↓reduceDIte,Comp.bind_val',Comp.emit_val,scanRangeMinimum_val]
      by_cases hrest:node∈rest
      · exact ih _ hrest
      · have he:node=n := (List.mem_cons.mp hm).resolve_right hrest
        subst n
        have untouched:∀ (items:List DyadicNode) (initial:DyadicNode→KeyEntry k), node∉items→
            (initializeNodeMinima keys items initial).val node=initial node := by
          intro items
          induction items with
          | nil=>intro initial _;rfl
          | cons j items ih=>
            intro initial hnot
            have hne:node≠j:=fun he=>hnot (List.mem_cons.mpr (Or.inl he))
            have htail:node∉items:=fun hh=>hnot (List.mem_cons.mpr (Or.inr hh))
            simp only [initializeNodeMinima,Comp.bind_val',Comp.emit_val]
            split_ifs with hj
            · simp only [Comp.bind_val',Comp.emit_val]
              rw [ih _ htail,Function.update_of_ne hne]
            · exact ih _ htail
        rw [untouched _ _ hrest,Function.update_self]
    · simp only [hn,↓reduceDIte]
      apply ih cache
      rcases List.mem_cons.mp hm with he | hh
      · subst n;exact False.elim (hn hu)
      · exact hh

theorem initializeNodeMinima_cost {k : ℕ} (keys : Fin k→WithTop ℝ)
    (nodes : List DyadicNode) (cache : DyadicNode→KeyEntry k) :
    (initializeNodeMinima keys nodes cache).cost≤
      3*nodes.length+6*(nodes.map (fun node=>node.hi-node.lo)).sum := by
  induction nodes generalizing cache with
  | nil=>simp [initializeNodeMinima]
  | cons node rest ih=>
    simp only [initializeNodeMinima,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    split_ifs with hu
    · have hs:=scanRangeMinimum_cost keys node.lo node.hi (DyadicNode.lo_lt_hi node) hu
      have hr:=ih (Function.update cache node (scanRangeMinimum keys node.lo node.hi
        (DyadicNode.lo_lt_hi node) hu).val)
      simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      omega
    · have hr:=ih cache;omega

noncomputable def storedDyadicInit {k : ℕ} (hk:1≤k) (keys:Fin k→WithTop ℝ) : Comp (DyadicState k hk) :=
  let h:=Nat.clog 2 k
  let nodes:=dyadicDecomp h 0 k
  Comp.bind (Comp.emit .arrayRead (keys ⟨0,by omega⟩)) fun first=>
  Comp.bind (initializeNodeMinima keys nodes (fun _=>⟨first,⟨0,by omega⟩⟩)) fun cache=>
  Comp.bind (scanCachedNodeMinima cache nodes ⟨first,⟨0,by omega⟩⟩) fun allMin=>
  Comp.emitN .arrayWrite (8*k+10*(2*h+1))
    {keys:=keys,cuts:=∅,
     nodeOf:=fun i=>(pickNode h 0 k i (Nat.zero_le _) i.isLt (Nat.le_pow_clog (by norm_num) k)).val,
     nodeMin:=cache,nodeOwner:=fun _=>0,descHi:=fun _=>k,descNodes:=fun _=>nodes,descMin:=fun _=>allMin}

theorem storedDyadicInit_valid {k : ℕ} (hk:1≤k) (keys:Fin k→WithTop ℝ) :
    DyadicValid (storedDyadicInit hk keys).val keys ∅ := by
  let h:=Nat.clog 2 k
  let nodes:=dyadicDecomp h 0 k
  let first:KeyEntry k:=⟨keys ⟨0,by omega⟩,⟨0,by omega⟩⟩
  let cache:=(initializeNodeMinima keys nodes (fun _=>first)).val
  have hc:∀ u∈nodes, ∀ (hlo:u.lo<u.hi) (hhi:u.hi≤k), cache u=rangeMin keys u.lo u.hi hlo hhi := by
    intro u hu hlo hhi
    exact initializeNodeMinima_val keys nodes (fun _=>first) u hhi hu
  have hall:(scanCachedNodeMinima cache nodes first).val=rangeMin keys 0 k (by omega) (le_refl k) := by
    apply scanCachedNodeMinima_range keys cache nodes first 0 k (by omega) (le_refl k)
    · exact ⟨⟨0,by omega⟩,le_rfl,by omega,rfl⟩
    · intro u hu
      have hb:=dyadicDecompFrom_bounds h 0 0 k u hu
      exact ⟨hb.2.1,hb.2.2.1,hc u hu hb.2.1 hb.2.2.1,hb.1,hb.2.2.1⟩
    · intro j hj1 hj2
      exact dyadicDecompFrom_cover h 0 0 k j.val hj1 hj2 (by simp)
        (lt_of_lt_of_le j.isLt (by simpa using (show k≤2^h from Nat.le_pow_clog (by norm_num) k)))
  unfold storedDyadicInit DyadicValid
  simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val]
  refine ⟨trivial,trivial,?_,?_⟩
  · intro i
    simp only [intervalLo_empty,intervalHi_empty]
    have hp:=(pickNode h 0 k i (Nat.zero_le _) i.isLt (Nat.le_pow_clog (by norm_num) k)).property
    refine ⟨hp.1,hp.2.1,hp.2.2,trivial,trivial,trivial,?_⟩
    change (scanCachedNodeMinima cache nodes first).val=specFindMin keys ∅ i
    rw [hall]
    simp only [specFindMin,intervalLo_empty,intervalHi_empty]
  · intro i u hu
    simp only [intervalLo_empty,intervalHi_empty] at hu ⊢
    have hb:=dyadicDecompFrom_bounds h 0 0 k u hu
    exact ⟨trivial,hb.2.1,hb.2.2.1,hc u hu hb.2.1 hb.2.2.1⟩

private theorem dyadicInit_width_sum {k : ℕ} (h:ℕ) :
    ((dyadicDecomp h 0 k).map (fun node=>node.hi-node.lo)).sum≤k := by
  have hm:((dyadicDecomp h 0 k).map (fun node=>node.hi-node.lo)).sum=
      ((dyadicDecomp h 0 k).map (fun node=>dyadicOverlap node 0 k)).sum := by
    congr 1
    apply List.map_congr_left
    intro node hn
    have hb:=dyadicDecompFrom_bounds h 0 0 k node hn
    simp [dyadicOverlap,min_eq_left hb.2.2.1]
  rw [hm]
  exact dyadicDecomp_overlap_sum_le h 0 k 0 k

theorem storedDyadicInit_cost {k : ℕ} (hk:1≤k) (keys:Fin k→WithTop ℝ) :
    (storedDyadicInit hk keys).cost+dyadicRemCost (storedDyadicInit hk keys).val≤80*k*(1+Nat.clog 2 k) := by
  let h:=Nat.clog 2 k
  let nodes:=dyadicDecomp h 0 k
  let first:KeyEntry k:=⟨keys ⟨0,by omega⟩,⟨0,by omega⟩⟩
  let cache:=(initializeNodeMinima keys nodes (fun _=>first)).val
  have hn:nodes.length≤2*h+1 := dyadicDecompFrom_length_le h 0 0 k
  have hw: (nodes.map (fun node=>node.hi-node.lo)).sum≤k := dyadicInit_width_sum h
  have hi:=initializeNodeMinima_cost keys nodes (fun _=>first)
  have hd:=scanCachedNodeMinima_cost cache nodes first
  have hpow:∀x:ℕ,x≤2^x := by
    intro x
    induction x with
    | zero=>simp
    | succ x ih=>have hh:1≤2^x:=Nat.one_le_two_pow;rw [pow_succ];omega
  have hlog:h≤k:=Nat.clog_le_of_le_pow (hpow k)
  have hp:(∑ i:Fin k,(pickNode h 0 k i (Nat.zero_le _) i.isLt (Nat.le_pow_clog (by norm_num) k)).val.level)≤k*h := by
    calc _≤∑ _i:Fin k,h := by
          apply Finset.sum_le_sum
          intro i _
          exact (dyadicDecompFrom_bounds h 0 0 k _
            (pickNode h 0 k i (Nat.zero_le _) i.isLt (Nat.le_pow_clog (by norm_num) k)).property.1).2.2.2.1
         _=k*h:=by simp
  unfold storedDyadicInit dyadicRemCost dyadicPotential
  simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,Comp.emitN_val,
    Finset.card_empty,Nat.sub_zero]
  change 1+((initializeNodeMinima keys nodes (fun _=>first)).cost+
    ((scanCachedNodeMinima cache nodes first).cost+(8*k+10*(2*h+1))))+
    (20*(2*h+2)*(k-1)+8*(∑ i:Fin k,(pickNode h 0 k i (Nat.zero_le _) i.isLt
      (Nat.le_pow_clog (by norm_num) k)).val.level))≤80*k*(1+h)
  have hk1:k-1≤k:=Nat.sub_le k 1
  nlinarith

/-- **Lemma 3.10 (`lem:dyadic-minima`)**: The dyadic representation as an `SFMFamily`
with `initSplitBudget k = 80 * k * (1 + Nat.clog 2 k)` and `O(1)` worst-case
`decrease`, `findMin`, and `descId`. -/
noncomputable def specDyadicSFM : SFMFamily where
  State := DyadicState
  Valid := DyadicValid
  remCost := dyadicRemCost
  budgetPerElem := fun k => 80 * (1 + Nat.clog 2 k)
  budgetPerElem_mono := by
    intro a b hab
    dsimp only
    have := Nat.clog_mono_right 2 hab
    omega
  decCost := 18
  findCost := 3
  descCost := 2
  init := fun {k hk} keys => dyadicInit hk keys
  split := fun st pos => dyadicSplit st pos
  decrease := fun st i val => dyadicDecrease st i val
  findMin := fun st i => dyadicFindMin st i
  descId := fun st i => dyadicDescId st i
  init_valid := by
    intro k hk keys
    unfold dyadicInit DyadicValid
    simp only [Comp.emitN_val]
    set h := Nat.clog 2 k
    have hkpow : k ≤ 2 ^ h := Nat.le_pow_clog (by norm_num) k
    refine ⟨trivial, trivial, ?_, ?_⟩
    · intro i
      have hlo := intervalLo_empty i.val
      have hhi := intervalHi_empty k i.val i.isLt
      have hpick := (pickNode h 0 k i (Nat.zero_le _) i.isLt hkpow).property
      refine ⟨by simpa [hlo, hhi] using hpick.1, hpick.2.1, hpick.2.2,
        by simp [hlo], by simp [hhi], by simp [hlo, hhi], ?_⟩
      unfold specFindMin
      simp only [hlo, hhi]
    · intro i u hu
      have hlo := intervalLo_empty i.val
      have hhi := intervalHi_empty k i.val i.isLt
      rw [hlo, hhi] at hu
      have hb := dyadicDecompFrom_bounds h 0 0 k u hu
      refine ⟨by simp [hlo], hb.2.1, hb.2.2.1, ?_⟩
      simp [hb.2.1, hb.2.2.1]
  init_cost := by
    intro k hk keys
    unfold dyadicInit dyadicRemCost dyadicPotential
    simp only [Comp.emitN_cost, Comp.emitN_val, Finset.card_empty, Nat.sub_zero]
    have hpot : (∑ i : Fin k, (pickNode (Nat.clog 2 k) 0 k i (Nat.zero_le _) i.isLt (Nat.le_pow_clog (by norm_num) k)).val.level) ≤
        k * Nat.clog 2 k := by
      calc (∑ i : Fin k, (pickNode (Nat.clog 2 k) 0 k i (Nat.zero_le _) i.isLt (Nat.le_pow_clog (by norm_num) k)).val.level)
          ≤ ∑ _i : Fin k, Nat.clog 2 k := by
            apply Finset.sum_le_sum
            intro i _
            exact (dyadicDecompFrom_bounds (Nat.clog 2 k) 0 0 k _ (pickNode (Nat.clog 2 k) 0 k i (Nat.zero_le _) i.isLt (Nat.le_pow_clog (by norm_num) k)).property.1).2.2.2.1
        _ = k * Nat.clog 2 k := by simp
    have hk1 : k - 1 ≤ k := Nat.sub_le k 1
    nlinarith
  split_valid := by
    intro k hk st keys cuts pos hvc hval hpos0 hpos_not
    obtain ⟨hkeys, hcuts, hi_spec, hu_spec⟩ := hval
    subst hkeys; subst hcuts
    unfold dyadicSplit DyadicValid
    let h := Nat.clog 2 k
    have hkpow : k ≤ 2 ^ h := Nat.le_pow_clog (by norm_num) k
    let lo := intervalLo st.cuts pos.val
    let hi := intervalHi k st.cuts pos.val pos.isLt
    have hpos_spec := hi_spec pos
    have hlo_eq : st.nodeOwner (st.nodeOf pos) = lo := hpos_spec.2.2.2.1
    have hhi_eq : st.descHi lo = hi := hpos_spec.2.2.2.2.1
    have hnodes_eq : st.descNodes lo = dyadicDecomp h lo hi := hpos_spec.2.2.2.2.2.1
    have hcases := interval_insert_cases hpos0 pos.isLt hpos_not
    have hlo_lt : lo < pos.val := hcases.1
    have hhi_gt : pos.val < hi := hcases.2.1
    have hhi_le : hi ≤ k := intervalHi_le k st.cuts pos.val pos.isLt
    have hsplit := dyadicDecompFrom_split h 0 lo hi pos.val hlo_lt hhi_gt
    dsimp only
    rw [hlo_eq, hhi_eq, hnodes_eq]
    unfold dyadicSplitWith
    simp only [Comp.emitN_val]
    dsimp only [lo, hi, h]
    let leftNodes := dyadicDecomp h lo pos.val
    let rightNodes := dyadicDecomp h pos.val hi
    let strad? := (dyadicDecomp h lo hi).find? (fun u => decide (u.lo < pos.val ∧ pos.val < u.hi))
    -- Disjointness: no node in `leftNodes` can be in `rightNodes`
    have hLR_disj : ∀ u, u ∈ leftNodes → u ∉ rightNodes := by
      intro u huL huR
      have h1 := (dyadicDecompFrom_bounds h 0 lo pos.val u huL).2.2.1
      have h2 := (dyadicDecompFrom_bounds h 0 pos.val hi u huR).1
      have h3 := DyadicNode.lo_lt_hi u
      omega
    -- Any node in `dyadicDecomp h lo' hi'` for an untouched interval `[lo', hi')` is NOT in `leftNodes` or `rightNodes`
    have hout_not_LR : ∀ j : Fin k, j.val < lo ∨ hi ≤ j.val →
        ∀ u ∈ dyadicDecomp h (intervalLo st.cuts j.val) (intervalHi k st.cuts j.val j.isLt),
          u ∉ leftNodes ∧ u ∉ rightNodes := by
      intro j hjout u hu
      have hb := dyadicDecompFrom_bounds h 0 (intervalLo st.cuts j.val) (intervalHi k st.cuts j.val j.isLt) u hu
      have hdisj_int : intervalHi k st.cuts j.val j.isLt ≤ lo ∨ hi ≤ intervalLo st.cuts j.val := by
        rcases hjout with hjl | hjh
        · left
          rcases intervalLo_mem st.cuts pos.val with h0 | hm
          · omega
          · exact intervalHi_le_of_mem j.isLt hm hjl
        · right
          rcases intervalHi_mem k st.cuts pos.val pos.isLt with hk' | hm
          · omega
          · exact le_intervalLo_of_mem hm hjh
      constructor
      · intro huL
        have hbL := dyadicDecompFrom_bounds h 0 lo pos.val u huL
        omega
      · intro huR
        have hbR := dyadicDecompFrom_bounds h 0 pos.val hi u huR
        omega
    -- Helper: if `strad? = none`, then `dyadicDecomp h lo hi = leftNodes ++ rightNodes`
    have hstrad_none : strad? = none →
        dyadicDecomp h lo hi = leftNodes ++ rightNodes ∧
        ∀ u ∈ dyadicDecomp h lo hi, u.hi ≤ pos.val ∨ pos.val ≤ u.lo := by
      intro hnone
      rcases hsplit with hgood | ⟨u, hu, h1, h2, _⟩
      · exact hgood
      · exfalso
        have := List.find?_eq_none.mp hnone u hu
        simp [h1, h2] at this
    -- Helper: if `strad? = some u`, then `u ∈ dyadicDecomp h lo hi`, `u.lo < pos.val < u.hi`
    have hstrad_some : ∀ u, strad? = some u →
        u ∈ dyadicDecomp h lo hi ∧ u.lo < pos.val ∧ pos.val < u.hi := by
      intro u hsome
      dsimp only [strad?] at hsome
      have hmem := List.mem_of_find?_eq_some hsome
      have hpred := List.find?_some hsome
      exact ⟨hmem, (of_decide_eq_true hpred).1, (of_decide_eq_true hpred).2⟩
    refine ⟨trivial, trivial, ?_, ?_⟩
    · intro j
      by_cases hjout : j.val < lo ∨ hi ≤ j.val
      · -- Untouched interval!
        have ⟨hlo', hhi'⟩ := hcases.2.2.1 j.val j.isLt hjout
        have hjs := hi_spec j
        have hlo_ne_lo : intervalLo st.cuts j.val ≠ lo := by
          rcases hjout with hjl | hjh
          · have := intervalLo_le st.cuts j.val; omega
          · have hhi_le_lo : hi ≤ intervalLo st.cuts j.val := by
              rcases intervalHi_mem k st.cuts pos.val pos.isLt with hk' | hm
              · omega
              · exact le_intervalLo_of_mem hm hjh
            omega
        have hlo_ne_pos : intervalLo st.cuts j.val ≠ pos.val := by
          rcases hjout with hjl | hjh
          · have := intervalLo_le st.cuts j.val; omega
          · have hhi_le_lo : hi ≤ intervalLo st.cuts j.val := by
              rcases intervalHi_mem k st.cuts pos.val pos.isLt with hk' | hm
              · omega
              · exact le_intervalLo_of_mem hm hjh
            omega
        have hnode_same : (match (dyadicDecomp (Nat.clog 2 k) (intervalLo st.cuts pos.val) (intervalHi k st.cuts pos.val pos.isLt)).find? (fun u => decide (u.lo < pos.val ∧ pos.val < u.hi)) with
            | none => st.nodeOf j
            | some u =>
              if hju : u.lo ≤ j.val ∧ j.val < u.hi then
                if hjp : j.val < pos.val then
                  if h1 : intervalLo st.cuts pos.val ≤ j.val ∧ pos.val ≤ 2 ^ Nat.clog 2 k then (pickNode (Nat.clog 2 k) (intervalLo st.cuts pos.val) pos.val j h1.1 hjp h1.2).val else st.nodeOf j
                else
                  if h2 : pos.val ≤ j.val ∧ j.val < intervalHi k st.cuts pos.val pos.isLt ∧ intervalHi k st.cuts pos.val pos.isLt ≤ 2 ^ Nat.clog 2 k then (pickNode (Nat.clog 2 k) pos.val (intervalHi k st.cuts pos.val pos.isLt) j h2.1 h2.2.1 h2.2.2).val else st.nodeOf j
              else st.nodeOf j) = st.nodeOf j := by
          have haux : ∀ (opt : Option DyadicNode), opt = strad? →
              (match opt with
              | none => st.nodeOf j
              | some u =>
                if hju : u.lo ≤ j.val ∧ j.val < u.hi then
                  if hjp : j.val < pos.val then
                    if h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h then (pickNode h lo pos.val j h1.1 hjp h1.2).val else st.nodeOf j
                  else
                    if h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h then (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val else st.nodeOf j
                else st.nodeOf j) = st.nodeOf j := by
            intro opt hopt
            cases opt with
            | none => rfl
            | some u =>
              have ⟨hu, _, _⟩ := hstrad_some u hopt.symm
              have hb := dyadicDecompFrom_bounds h 0 lo hi u hu
              have hnot : ¬ (u.lo ≤ j.val ∧ j.val < u.hi) := by omega
              simp [hnot]
          exact haux strad? rfl
        have ⟨hnL, hnR⟩ := hout_not_LR j hjout (st.nodeOf j) hjs.1
        dsimp only [leftNodes, rightNodes, lo, hi, h] at hnL hnR hlo_ne_lo
        simp only [hlo', hhi']
        rw [hnode_same]
        refine ⟨hjs.1, hjs.2.1, hjs.2.2.1, by simp [hnL, hnR, hjs.2.2.2.1],
          by simp [Function.update_of_ne hlo_ne_pos, Function.update_of_ne hlo_ne_lo, hjs.2.2.2.2.1],
          by simp [Function.update_of_ne hlo_ne_pos, Function.update_of_ne hlo_ne_lo, hjs.2.2.2.2.2.1], ?_⟩
        simp only [Function.update_of_ne hlo_ne_pos, Function.update_of_ne hlo_ne_lo, hjs.2.2.2.2.2.2]
        unfold specFindMin
        simp only [hlo', hhi']
      · by_cases hjp : j.val < pos.val
        · -- Left half `[lo, pos.val)`
          have hj_in : lo ≤ j.val ∧ j.val < pos.val := by omega
          have ⟨hlo', hhi'⟩ := hcases.2.2.2.1 j.val j.isLt hj_in.1 hj_in.2
          let u' := match (generalizing := false) strad? with
            | none => st.nodeOf j
            | some u =>
              if hju : u.lo ≤ j.val ∧ j.val < u.hi then
                if hjp' : j.val < pos.val then
                  if h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h then (pickNode h lo pos.val j h1.1 hjp' h1.2).val else st.nodeOf j
                else
                  if h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h then (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val else st.nodeOf j
              else st.nodeOf j
          have hnode_prop : u' ∈ leftNodes ∧ u'.lo ≤ j.val ∧ j.val < u'.hi := by
            have haux : ∀ (opt : Option DyadicNode), opt = strad? →
                let v' := match opt with
                  | none => st.nodeOf j
                  | some u =>
                    if hju : u.lo ≤ j.val ∧ j.val < u.hi then
                      if hjp' : j.val < pos.val then
                        if h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h then (pickNode h lo pos.val j h1.1 hjp' h1.2).val else st.nodeOf j
                      else
                        if h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h then (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val else st.nodeOf j
                    else st.nodeOf j
                v' ∈ leftNodes ∧ v'.lo ≤ j.val ∧ j.val < v'.hi := by
              intro opt hopt
              cases opt with
              | none =>
                dsimp only
                have ⟨heq, _⟩ := hstrad_none hopt.symm
                have hjs := hi_spec j
                have ⟨hjlo, hjhi⟩ := interval_eq_of_mem (cuts := st.cuts) pos.isLt j.isLt (by omega) (by omega)
                have hmem : st.nodeOf j ∈ dyadicDecomp h lo hi := by simpa [hjlo, hjhi] using hjs.1
                rw [heq] at hmem
                rcases List.mem_append.mp hmem with hL | hR
                · exact ⟨hL, hjs.2.1, hjs.2.2.1⟩
                · exfalso
                  have hbR := (dyadicDecompFrom_bounds h 0 pos.val hi _ hR).1
                  have := hjs.2.2.1; omega
              | some u =>
                dsimp only
                by_cases hju : u.lo ≤ j.val ∧ j.val < u.hi
                · have h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h := ⟨hj_in.1, by omega⟩
                  simp only [hju, hjp, h1, ↓reduceDIte]
                  exact (pickNode h lo pos.val j h1.1 hjp h1.2).property
                · simp only [hju, ↓reduceDIte]
                  have hjs := hi_spec j
                  have ⟨hjlo, hjhi⟩ := interval_eq_of_mem (cuts := st.cuts) pos.isLt j.isLt (by omega) (by omega)
                  have hmem : st.nodeOf j ∈ dyadicDecomp h lo hi := by simpa [hjlo, hjhi] using hjs.1
                  obtain ⟨v, hvL, hv1, hv2⟩ := dyadicDecompFrom_cover h 0 lo pos.val j.val hj_in.1 hj_in.2 (by simp) (by simp; omega)
                  rcases hsplit with ⟨heq, _⟩ | ⟨u', hu', h1', h2', _, _, hmL, _⟩
                  · have hv_mem : v ∈ dyadicDecomp h lo hi := by unfold dyadicDecomp; rw [heq]; exact List.mem_append_left _ hvL
                    have heqv := dyadicDecompFrom_unique h 0 lo hi (st.nodeOf j) v j.val hmem hv_mem hjs.2.1 hjs.2.2.1 hv1 hv2
                    rw [heqv]; exact ⟨hvL, hv1, hv2⟩
                  · have ⟨hu_mem, hu1, hu2⟩ := hstrad_some u hopt.symm
                    have hu_eq : u = u' := dyadicDecompFrom_unique h 0 lo hi u u' pos.val hu_mem hu' (le_of_lt hu1) hu2 (le_of_lt h1') h2'
                    subst hu_eq
                    rcases hmL v hvL with hv_old | hv_sub
                    · have heqv := dyadicDecompFrom_unique h 0 lo hi (st.nodeOf j) v j.val hmem hv_old hjs.2.1 hjs.2.2.1 hv1 hv2
                      rw [heqv]; exact ⟨hvL, hv1, hv2⟩
                    · exfalso
                      have hb := dyadicDecompFrom_bounds u.level u.idx u.lo pos.val v hv_sub
                      exact hju ⟨le_trans hb.1 hv1, lt_of_lt_of_le hv2 (le_of_lt (lt_of_le_of_lt hb.2.2.1 hu2))⟩
            exact haux strad? rfl
          have hlo_ne_pos : intervalLo st.cuts pos.val ≠ pos.val := ne_of_lt hlo_lt
          dsimp only [u', strad?, leftNodes, lo, hi, h] at hnode_prop hlo_lt hhi_gt hhi_le
          simp only [hlo', hhi']
          refine ⟨hnode_prop.1, hnode_prop.2.1, hnode_prop.2.2,
            by simp only [hnode_prop.1, ↓reduceIte],
            by simp only [Function.update_of_ne hlo_ne_pos, Function.update_self],
            by simp only [Function.update_of_ne hlo_ne_pos, Function.update_self], ?_⟩
          simp only [Function.update_of_ne hlo_ne_pos, Function.update_self, hlo_lt, le_of_lt pos.isLt, and_self, ↓reduceDIte]
          unfold specFindMin
          simp only [hlo', hhi']
        · -- Right half `[pos.val, hi)`
          have hj_in : pos.val ≤ j.val ∧ j.val < hi := by omega
          have ⟨hlo', hhi'⟩ := hcases.2.2.2.2 j.val j.isLt hj_in.1 hj_in.2
          let u' := match (generalizing := false) strad? with
            | none => st.nodeOf j
            | some u =>
              if hju : u.lo ≤ j.val ∧ j.val < u.hi then
                if hjp' : j.val < pos.val then
                  if h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h then (pickNode h lo pos.val j h1.1 hjp' h1.2).val else st.nodeOf j
                else
                  if h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h then (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val else st.nodeOf j
              else st.nodeOf j
          have hnode_prop : u' ∈ rightNodes ∧ u'.lo ≤ j.val ∧ j.val < u'.hi := by
            have haux : ∀ (opt : Option DyadicNode), opt = strad? →
                let v' := match opt with
                  | none => st.nodeOf j
                  | some u =>
                    if hju : u.lo ≤ j.val ∧ j.val < u.hi then
                      if hjp' : j.val < pos.val then
                        if h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h then (pickNode h lo pos.val j h1.1 hjp' h1.2).val else st.nodeOf j
                      else
                        if h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h then (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val else st.nodeOf j
                    else st.nodeOf j
                v' ∈ rightNodes ∧ v'.lo ≤ j.val ∧ j.val < v'.hi := by
              intro opt hopt
              cases opt with
              | none =>
                dsimp only
                have ⟨heq, _⟩ := hstrad_none hopt.symm
                have hjs := hi_spec j
                have ⟨hjlo, hjhi⟩ := interval_eq_of_mem (cuts := st.cuts) pos.isLt j.isLt (by omega) (by omega)
                have hmem : st.nodeOf j ∈ dyadicDecomp h lo hi := by simpa [hjlo, hjhi] using hjs.1
                rw [heq] at hmem
                rcases List.mem_append.mp hmem with hL | hR
                · exfalso
                  have hbL := (dyadicDecompFrom_bounds h 0 lo pos.val _ hL).2.2.1
                  have := hjs.2.1; omega
                · exact ⟨hR, hjs.2.1, hjs.2.2.1⟩
              | some u =>
                dsimp only
                by_cases hju : u.lo ≤ j.val ∧ j.val < u.hi
                · have h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h := ⟨hj_in.1, hj_in.2, by omega⟩
                  simp only [hju, hjp, h2, ↓reduceDIte]
                  exact (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).property
                · simp only [hju, ↓reduceDIte]
                  have hjs := hi_spec j
                  have ⟨hjlo, hjhi⟩ := interval_eq_of_mem (cuts := st.cuts) pos.isLt j.isLt (by omega) (by omega)
                  have hmem : st.nodeOf j ∈ dyadicDecomp h lo hi := by simpa [hjlo, hjhi] using hjs.1
                  obtain ⟨v, hvR, hv1, hv2⟩ := dyadicDecompFrom_cover h 0 pos.val hi j.val hj_in.1 hj_in.2 (by simp) (by simp; omega)
                  rcases hsplit with ⟨heq, _⟩ | ⟨u', hu', h1', h2', _, _, _, hmR⟩
                  · have hv_mem : v ∈ dyadicDecomp h lo hi := by unfold dyadicDecomp; rw [heq]; exact List.mem_append_right _ hvR
                    have heqv := dyadicDecompFrom_unique h 0 lo hi (st.nodeOf j) v j.val hmem hv_mem hjs.2.1 hjs.2.2.1 hv1 hv2
                    rw [heqv]; exact ⟨hvR, hv1, hv2⟩
                  · have ⟨hu_mem, hu1, hu2⟩ := hstrad_some u hopt.symm
                    have hu_eq : u = u' := dyadicDecompFrom_unique h 0 lo hi u u' pos.val hu_mem hu' (le_of_lt hu1) hu2 (le_of_lt h1') h2'
                    subst hu_eq
                    rcases hmR v hvR with hv_old | hv_sub
                    · have heqv := dyadicDecompFrom_unique h 0 lo hi (st.nodeOf j) v j.val hmem hv_old hjs.2.1 hjs.2.2.1 hv1 hv2
                      rw [heqv]; exact ⟨hvR, hv1, hv2⟩
                    · exfalso
                      have hb := dyadicDecompFrom_bounds u.level u.idx pos.val u.hi v hv_sub
                      exact hju ⟨le_trans (le_of_lt hu1) (le_trans hb.1 hv1), lt_of_lt_of_le hv2 hb.2.2.1⟩
            exact haux strad? rfl
          have hnotL : u' ∉ leftNodes := fun hL => hLR_disj _ hL hnode_prop.1
          dsimp only [u', strad?, leftNodes, rightNodes, lo, hi, h] at hnode_prop hnotL hhi_gt hhi_le
          simp only [hlo', hhi']
          refine ⟨hnode_prop.1, hnode_prop.2.1, hnode_prop.2.2,
            by simp only [hnotL, hnode_prop.1, ↓reduceIte],
            by simp only [Function.update_self],
            by simp only [Function.update_self], ?_⟩
          simp only [Function.update_self, hhi_gt, hhi_le, and_self, ↓reduceDIte]
          unfold specFindMin
          simp only [hlo', hhi']
    · intro j u hu
      by_cases hjout : j.val < lo ∨ hi ≤ j.val
      · have ⟨hlo', hhi'⟩ := hcases.2.2.1 j.val j.isLt hjout
        simp only [hlo', hhi'] at hu ⊢
        have ⟨hnL, hnR⟩ := hout_not_LR j hjout u hu
        dsimp only [leftNodes, rightNodes, lo, hi, h] at hnL hnR
        have hus := hu_spec j u hu
        refine ⟨by simp [hnL, hnR, hus.1], ?_⟩
        obtain ⟨h1, h2, hmin⟩ := hus.2
        exact ⟨h1, h2, by simp [hnL, hnR, hmin]⟩
      · by_cases hjp : j.val < pos.val
        · have ⟨hlo', hhi'⟩ := hcases.2.2.2.1 j.val j.isLt (by omega) hjp
          simp only [hlo', hhi'] at hu ⊢
          have hb := dyadicDecompFrom_bounds h 0 lo pos.val u hu
          refine ⟨by simp [hu], hb.2.1, by omega, by simp [hu, hb.2.1, show u.hi ≤ k by omega]⟩
        · have ⟨hlo', hhi'⟩ := hcases.2.2.2.2 j.val j.isLt (by omega) (by omega)
          simp only [hlo', hhi'] at hu ⊢
          have hb := dyadicDecompFrom_bounds h 0 pos.val hi u hu
          have hnL : u ∉ leftNodes := fun hL => hLR_disj u hL hu
          dsimp only [leftNodes, lo, hi, h] at hnL
          refine ⟨by simp [hnL, hu], hb.2.1, by omega, by simp [hu, hb.2.1, show u.hi ≤ k by omega]⟩
  split_cost := by
    intro k hk st keys cuts pos hvc hval hpos0 hpos_not
    obtain ⟨hkeys, hcuts, hi_spec, _⟩ := hval
    subst hkeys; subst hcuts
    unfold dyadicSplit dyadicRemCost dyadicPotential
    set h := Nat.clog 2 k
    have hkpow : k ≤ 2 ^ h := Nat.le_pow_clog (by norm_num) k
    set lo := intervalLo st.cuts pos.val
    set hi := intervalHi k st.cuts pos.val pos.isLt
    have hpos_spec := hi_spec pos
    have hlo_eq : st.nodeOwner (st.nodeOf pos) = lo := hpos_spec.2.2.2.1
    have hhi_eq : st.descHi lo = hi := hpos_spec.2.2.2.2.1
    have hnodes_eq : st.descNodes lo = dyadicDecomp h lo hi := hpos_spec.2.2.2.2.2.1
    have hcases := interval_insert_cases hpos0 pos.isLt hpos_not
    have hlo_lt : lo < pos.val := hcases.1
    have hhi_gt : pos.val < hi := hcases.2.1
    have hhi_le : hi ≤ k := intervalHi_le k st.cuts pos.val pos.isLt
    have hcard_lt : st.cuts.card < k - 1 := by
      have h1 := validCuts_card_le (validCuts_insert hvc hpos0 pos.isLt)
      rw [Finset.card_insert_of_notMem hpos_not] at h1
      omega
    have hcard_sub : k - 1 - (insert pos.val st.cuts).card + 1 = k - 1 - st.cuts.card := by
      rw [Finset.card_insert_of_notMem hpos_not]; omega
    dsimp only
    rw [hlo_eq, hhi_eq, hnodes_eq]
    unfold dyadicSplitWith
    simp only [Comp.emitN_cost, Comp.emitN_val]
    have hpot_drop :
        (∑ j : Fin k, (match (dyadicDecomp h lo hi).find? (fun u : DyadicNode => decide (u.lo < pos.val ∧ pos.val < u.hi)) with
          | none => st.nodeOf j
          | some u =>
            if hju : u.lo ≤ j.val ∧ j.val < u.hi then
              if hjp : j.val < pos.val then
                if h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h then (pickNode h lo pos.val j h1.1 hjp h1.2).val else st.nodeOf j
              else
                if h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h then (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val else st.nodeOf j
            else st.nodeOf j).level) +
        (match (dyadicDecomp h lo hi).find? (fun u : DyadicNode => decide (u.lo < pos.val ∧ pos.val < u.hi)) with | none => 0 | some u => u.hi - u.lo) ≤
        ∑ j : Fin k, (st.nodeOf j).level := by
      cases hs : (dyadicDecomp h lo hi).find? (fun u : DyadicNode => decide (u.lo < pos.val ∧ pos.val < u.hi)) with
      | none => simp
      | some u =>
        have hu_mem := List.mem_of_find?_eq_some hs
        have hu_pred := List.find?_some hs
        have hu_strad := of_decide_eq_true hu_pred
        have hub := dyadicDecompFrom_bounds h 0 lo hi u hu_mem
        have hsplit := dyadicDecompFrom_split h 0 lo hi pos.val hlo_lt hhi_gt
        have hstrict : (∀ v ∈ dyadicDecomp h lo pos.val, v.lo < u.hi → u.lo < v.hi → v.level < u.level) ∧
            (∀ v ∈ dyadicDecomp h pos.val hi, v.lo < u.hi → u.lo < v.hi → v.level < u.level) := by
          rcases hsplit with ⟨_, hno⟩ | ⟨u', hu', h1', h2', hstL, hstR, hmL, hmR⟩
          · exfalso; rcases hno u hu_mem with h1 | h2 <;> omega
          · have hu_eq : u = u' := dyadicDecompFrom_unique h 0 lo hi u u' pos.val hu_mem hu'
              (le_of_lt hu_strad.1) hu_strad.2 (le_of_lt h1') h2'
            subst hu_eq
            constructor
            · intro v hvL h1 h2
              rcases hmL v hvL with hv_old | hv_sub
              · exfalso
                have hvb := dyadicDecompFrom_bounds h 0 lo pos.val v hvL
                set x := max u.lo v.lo
                have hx1 : u.lo ≤ x ∧ x < u.hi := ⟨le_max_left _ _, max_lt (DyadicNode.lo_lt_hi u) h1⟩
                have hx2 : v.lo ≤ x ∧ x < v.hi := ⟨le_max_right _ _, max_lt h2 (DyadicNode.lo_lt_hi v)⟩
                have heq := dyadicDecompFrom_unique h 0 lo hi u v x hu_mem hv_old hx1.1 hx1.2 hx2.1 hx2.2
                subst heq; omega
              · exact hstL v hv_sub
            · intro v hvR h1 h2
              rcases hmR v hvR with hv_old | hv_sub
              · exfalso
                have hvb := dyadicDecompFrom_bounds h 0 pos.val hi v hvR
                set x := max u.lo v.lo
                have hx1 : u.lo ≤ x ∧ x < u.hi := ⟨le_max_left _ _, max_lt (DyadicNode.lo_lt_hi u) h1⟩
                have hx2 : v.lo ≤ x ∧ x < v.hi := ⟨le_max_right _ _, max_lt h2 (DyadicNode.lo_lt_hi v)⟩
                have heq := dyadicDecompFrom_unique h 0 lo hi u v x hu_mem hv_old hx1.1 hx1.2 hx2.1 hx2.2
                subst heq; omega
              · exact hstR v hv_sub
        -- Every `j : Fin k` in `[u.lo, u.hi)` had `st.nodeOf j = u` and strictly drops level!
        have hdrop_elem : ∀ j : Fin k,
            (if hju : u.lo ≤ j.val ∧ j.val < u.hi then
              if hjp : j.val < pos.val then
                if h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h then (pickNode h lo pos.val j h1.1 hjp h1.2).val else st.nodeOf j
              else
                if h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h then (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).val else st.nodeOf j
            else st.nodeOf j).level + (if u.lo ≤ j.val ∧ j.val < u.hi then 1 else 0) ≤
            (st.nodeOf j).level := by
          intro j
          by_cases hju : u.lo ≤ j.val ∧ j.val < u.hi
          · have hjs := hi_spec j
            have ⟨hjlo, hjhi⟩ := interval_eq_of_mem (cuts := st.cuts) pos.isLt j.isLt (by omega) (by omega)
            have hmem : st.nodeOf j ∈ dyadicDecomp h lo hi := by simpa [hjlo, hjhi] using hjs.1
            have hst_eq : st.nodeOf j = u :=
              dyadicDecompFrom_unique h 0 lo hi (st.nodeOf j) u j.val hmem hu_mem hjs.2.1 hjs.2.2.1 hju.1 hju.2
            rw [hst_eq]
            simp only [hju, and_self, ↓reduceDIte, ↓reduceIte]
            by_cases hjp : j.val < pos.val
            · have h1 : lo ≤ j.val ∧ pos.val ≤ 2 ^ h := ⟨by omega, by omega⟩
              simp only [hjp, h1, and_self, ↓reduceDIte, ↓reduceIte]
              have hp := (pickNode h lo pos.val j h1.1 hjp h1.2).property
              have hlt := hstrict.1 _ hp.1 (by omega) (by omega)
              omega
            · have h2 : pos.val ≤ j.val ∧ j.val < hi ∧ hi ≤ 2 ^ h := ⟨by omega, by omega, by omega⟩
              simp only [hjp, h2, and_self, ↓reduceDIte, ↓reduceIte]
              have hp := (pickNode h pos.val hi j h2.1 h2.2.1 h2.2.2).property
              have hlt := hstrict.2 _ hp.1 (by omega) (by omega)
              omega
          · simp [hju]
        have hsum_drop := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hdrop_elem j)
        rw [Finset.sum_add_distrib] at hsum_drop
        have hcard_u : (∑ j : Fin k, if u.lo ≤ j.val ∧ j.val < u.hi then 1 else 0) = u.hi - u.lo := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hset : Finset.univ.filter (fun j : Fin k => u.lo ≤ j.val ∧ j.val < u.hi) =
              (Finset.Ico u.lo u.hi).attach.image (fun x => ⟨x.1, by
                have := (Finset.mem_Ico.mp x.2).2; omega⟩) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
              Finset.mem_Ico, Subtype.exists]
            constructor
            · intro h; exact ⟨j.val, h, by ext; rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [hset, Finset.card_image_of_injective]
          · simp [Nat.card_Ico]
          · intro x y hxy; ext; exact congrArg Fin.val hxy
        dsimp only
        rw [hcard_u] at hsum_drop
        exact hsum_drop
    have hmul_sub : 20 * (2 * h + 2) * (k - 1 - st.cuts.card) =
        20 * (2 * h + 2) * (k - 1 - (insert pos.val st.cuts).card) + 20 * (2 * h + 2) := by
      rw [← hcard_sub]; ring
    dsimp only [h] at *
    omega
  decrease_valid := by
    intro k hk st keys cuts i val hvc hval
    obtain ⟨hkeys, hcuts, hi_spec, hu_spec⟩ := hval
    subst hkeys; subst hcuts
    unfold dyadicDecrease DyadicValid
    simp only [Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val, KeyEntry.compMin_val]
    set keys' := Function.update st.keys i (min (st.keys i) val)
    set ui := st.nodeOf i
    set di := st.nodeOwner ui
    have hi_s := hi_spec i
    have hdi_eq : di = intervalLo st.cuts i.val := hi_s.2.2.2.1
    refine ⟨trivial, trivial, ?_, ?_⟩
    · intro j
      have hjs := hi_spec j
      refine ⟨hjs.1, hjs.2.1, hjs.2.2.1, hjs.2.2.2.1, hjs.2.2.2.2.1, hjs.2.2.2.2.2.1, ?_⟩
      by_cases hsame : intervalLo st.cuts j.val = di
      · rw [hsame, Function.update_self, ← hsame, hjs.2.2.2.2.2.2]
        have hlo_eq : intervalLo st.cuts j.val = intervalLo st.cuts i.val := by rw [hsame, hdi_eq]
        have hhi_eq : intervalHi k st.cuts j.val j.isLt = intervalHi k st.cuts i.val i.isLt := by
          have hi_in : intervalLo st.cuts j.val ≤ i.val ∧ i.val < intervalHi k st.cuts j.val j.isLt := by
            refine ⟨by rw [hlo_eq]; exact intervalLo_le st.cuts i.val, ?_⟩
            by_contra hge; push Not at hge
            rcases intervalHi_mem k st.cuts j.val j.isLt with hk' | hm
            · have := i.isLt; omega
            · have := le_intervalLo_of_mem hm hge
              have := lt_intervalHi k st.cuts j.val j.isLt
              have := intervalLo_le st.cuts j.val
              omega
          exact (interval_eq_of_mem j.isLt i.isLt hi_in.1 hi_in.2).2.symm
        unfold specFindMin
        have hi_in : intervalLo st.cuts j.val ≤ i.val ∧ i.val < intervalHi k st.cuts j.val j.isLt := by
          rw [hlo_eq, hhi_eq]; exact ⟨intervalLo_le _ _, lt_intervalHi _ _ _ _⟩
        exact (rangeMin_decrease_in st.keys _ _ i val hi_in.1 hi_in.2).symm
      · rw [Function.update_of_ne hsame, hjs.2.2.2.2.2.2]
        have hout : ¬ (intervalLo st.cuts j.val ≤ i.val ∧ i.val < intervalHi k st.cuts j.val j.isLt) := by
          intro hin
          have := (interval_eq_of_mem j.isLt i.isLt hin.1 hin.2).1
          exact hsame (by rw [hdi_eq, this])
        unfold specFindMin
        exact (rangeMin_decrease_out st.keys _ _ i val hout).symm
    · intro j u hu
      have hus := hu_spec j u hu
      refine ⟨hus.1, ?_⟩
      obtain ⟨h1, h2, hmin⟩ := hus.2
      refine ⟨h1, h2, ?_⟩
      by_cases hui : u = ui
      · subst hui
        rw [Function.update_self, hmin]
        exact (rangeMin_decrease_in st.keys h1 h2 i val hi_s.2.1 hi_s.2.2.1).symm
      · rw [Function.update_of_ne hui, hmin]
        have hout : ¬ (u.lo ≤ i.val ∧ i.val < u.hi) := by
          intro hin
          have hlo_u := dyadicDecompFrom_bounds (Nat.clog 2 k) 0 (intervalLo st.cuts j.val) (intervalHi k st.cuts j.val j.isLt) u hu
          have ⟨hlo_eq, hhi_eq⟩ := interval_eq_of_mem j.isLt i.isLt (le_trans hlo_u.1 hin.1) (lt_of_lt_of_le hin.2 hlo_u.2.2.1)
          have hui_mem : ui ∈ dyadicDecomp (Nat.clog 2 k) (intervalLo st.cuts j.val) (intervalHi k st.cuts j.val j.isLt) := by
            simpa [hlo_eq, hhi_eq] using hi_s.1
          exact hui (dyadicDecompFrom_unique (Nat.clog 2 k) 0 _ _ u ui i.val hu hui_mem hin.1 hin.2 hi_s.2.1 hi_s.2.2.1)
        exact (rangeMin_decrease_out st.keys h1 h2 i val hout).symm
  decrease_cost := by
    intro k hk st keys cuts i val _ _
    unfold dyadicDecrease dyadicRemCost dyadicPotential
    simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.bind_val',
      KeyEntry.compWithTopMin_cost, KeyEntry.compMin_cost]
    exact ⟨by omega, le_refl _⟩
  findMin_spec := by
    intro k hk st keys cuts i _ hval
    unfold dyadicFindMin
    simp only [Comp.bind_val', Comp.emit_val, Comp.bind_cost', Comp.emit_cost]
    have hs := hval.2.2.1 i
    rw [hs.2.2.2.1, hs.2.2.2.2.2.2]
    exact ⟨rfl, le_refl _⟩
  descId_spec := by
    intro k hk st keys cuts i _ hval
    unfold dyadicDescId
    simp only [Comp.bind_val', Comp.emit_val, Comp.bind_cost', Comp.emit_cost]
    exact ⟨(hval.2.2.1 i).2.2.2.1, le_refl _⟩

/-- Public dyadic implementation: comparisons initialize active minima, expose
only the cut node's members, and refresh descriptors from cached minima. The
state invariant and aggregate constants are unchanged. -/
noncomputable def dyadicSFM : SFMFamily :=
  {specDyadicSFM with
    init := fun {k hk} keys=>storedDyadicInit hk keys
    split := fun st pos=>storedDyadicSplit st pos
    init_valid := by
      intro k hk keys
      exact storedDyadicInit_valid hk keys
    init_cost := by
      intro k hk keys
      have h:=storedDyadicInit_cost hk keys
      change (storedDyadicInit hk keys).cost+dyadicRemCost (storedDyadicInit hk keys).val≤
        k*(80*(1+Nat.clog 2 k))
      nlinarith
    split_valid := by
      intro k hk st keys cuts pos hvc hval hpos0 hposnot
      change DyadicValid st keys cuts at hval
      have hv:DyadicValid st st.keys st.cuts := by
        simpa only [hval.1,hval.2.1] using hval
      rw [storedDyadicSplit_val st hv pos hpos0 (by simpa only [hval.2.1] using hposnot)]
      exact specDyadicSFM.split_valid st keys cuts pos hvc hval hpos0 hposnot
    split_cost := by
      intro k hk st keys cuts pos hvc hval hpos0 hposnot
      change DyadicValid st keys cuts at hval
      have hv:DyadicValid st st.keys st.cuts := by
        simpa only [hval.1,hval.2.1] using hval
      have hnot:pos.val∉st.cuts := by simpa only [hval.2.1] using hposnot
      have he:=storedDyadicSplit_val st hv pos hpos0 hnot
      have hc:=storedDyadicSplit_cost_le st hv pos hpos0 hnot
      have hb:=specDyadicSFM.split_cost st keys cuts pos hvc hval hpos0 hposnot
      change (storedDyadicSplit st pos).cost+dyadicRemCost (storedDyadicSplit st pos).val≤dyadicRemCost st
      rw [he]
      change (dyadicSplit st pos).cost+dyadicRemCost (dyadicSplit st pos).val≤dyadicRemCost st at hb
      omega}


end DyadicMinima

/-! ## Section 5: Generic One-Level Blocking Functor (Lemma 3.11) -/

section Blocking

/-- Block size `B = max 2 ⌈log₂(k + 1)⌉` from Section 3.5. -/
def sfmBlockSize (k : ℕ) : ℕ := max 2 (Nat.clog 2 (k + 1))

theorem sfmBlockSize_ge_two (k : ℕ) : 2 ≤ sfmBlockSize k := le_max_left _ _
theorem sfmBlockSize_pos (k : ℕ) : 0 < sfmBlockSize k := lt_of_lt_of_le (by norm_num) (sfmBlockSize_ge_two k)

/-- Number of blocks `k' = ⌈k / B⌉`. -/
def sfmNumBlocks (k : ℕ) : ℕ := (k + sfmBlockSize k - 1) / sfmBlockSize k

theorem sfmNumBlocks_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ sfmNumBlocks k := by
  unfold sfmNumBlocks
  exact Nat.div_pos (by have := sfmBlockSize_ge_two k; omega) (sfmBlockSize_pos k)

theorem sfmNumBlocks_le {k : ℕ} (hk : 1 ≤ k) : sfmNumBlocks k ≤ k := by
  unfold sfmNumBlocks
  have hB2 := sfmBlockSize_ge_two k
  have hle : k + sfmBlockSize k ≤ (k + 1) * sfmBlockSize k := by nlinarith
  have hlt : k + sfmBlockSize k - 1 < (k + 1) * sfmBlockSize k := by omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (sfmBlockSize_pos k)).mpr hlt)

theorem blockStart_lt {k : ℕ} (b : Fin (sfmNumBlocks k)) :
    b.val * sfmBlockSize k < k := by
  set B := sfmBlockSize k
  have hB := sfmBlockSize_pos k
  have h1 : b.val + 1 ≤ (k + B - 1) / B := Nat.succ_le_of_lt b.isLt
  have h2 : (b.val + 1) * B ≤ k + B - 1 :=
    le_trans (Nat.mul_le_mul_right B h1) (Nat.div_mul_le_self _ B)
  have h3 : (b.val + 1) * B = b.val * B + B := by ring
  omega

/-- Length of block `b`: `min k ((b + 1) * B) - b * B ∈ [1, B]`. -/
def sfmBlockLen (k : ℕ) (b : Fin (sfmNumBlocks k)) : ℕ :=
  min k ((b.val + 1) * sfmBlockSize k) - b.val * sfmBlockSize k

theorem sfmBlockLen_pos {k : ℕ} (b : Fin (sfmNumBlocks k)) : 1 ≤ sfmBlockLen k b := by
  unfold sfmBlockLen
  have h1 := blockStart_lt b
  have h2 : b.val * sfmBlockSize k < (b.val + 1) * sfmBlockSize k := by
    have := sfmBlockSize_pos k
    have : (b.val + 1) * sfmBlockSize k = b.val * sfmBlockSize k + sfmBlockSize k := by ring
    omega
  omega

theorem sfmBlockLen_le {k : ℕ} (b : Fin (sfmNumBlocks k)) :
    sfmBlockLen k b ≤ sfmBlockSize k := by
  unfold sfmBlockLen
  have : (b.val + 1) * sfmBlockSize k = b.val * sfmBlockSize k + sfmBlockSize k := by ring
  omega

theorem div_block_lt {k : ℕ} (i : Fin k) : i.val / sfmBlockSize k < sfmNumBlocks k := by
  have hB := sfmBlockSize_pos k
  have h1 : i.val / sfmBlockSize k * sfmBlockSize k + sfmBlockSize k ≤ k + sfmBlockSize k - 1 := by
    have := Nat.div_mul_le_self i.val (sfmBlockSize k); have := i.isLt; omega
  have h2 : (i.val / sfmBlockSize k + 1) * sfmBlockSize k ≤ k + sfmBlockSize k - 1 := by
    have : (i.val / sfmBlockSize k + 1) * sfmBlockSize k = i.val / sfmBlockSize k * sfmBlockSize k + sfmBlockSize k := by ring
    omega
  have h3 := (Nat.le_div_iff_mul_le hB).mpr h2
  unfold sfmNumBlocks; omega

/-- Local offset of `i : Fin k` within its block `⟨i.val / sfmBlockSize k, div_block_lt i⟩`. -/
def toBlockOff {k : ℕ} (i : Fin k) :
    Fin (sfmBlockLen k ⟨i.val / sfmBlockSize k, div_block_lt i⟩) :=
  ⟨i.val - (i.val / sfmBlockSize k) * sfmBlockSize k, by
    have hdiv : (i.val / sfmBlockSize k) * sfmBlockSize k + i.val % sfmBlockSize k = i.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i.val (sfmBlockSize k)
    have hmod := Nat.mod_lt i.val (sfmBlockSize_pos k)
    have hmul : (i.val / sfmBlockSize k + 1) * sfmBlockSize k =
        (i.val / sfmBlockSize k) * sfmBlockSize k + sfmBlockSize k := by ring
    unfold sfmBlockLen
    dsimp only
    have := i.isLt
    omega⟩

theorem toBlockOff_add {k : ℕ} (i : Fin k) :
    (i.val / sfmBlockSize k) * sfmBlockSize k + (toBlockOff i).val = i.val := by
  have hdiv : (i.val / sfmBlockSize k) * sfmBlockSize k + i.val % sfmBlockSize k = i.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i.val (sfmBlockSize k)
  dsimp only [toBlockOff]; omega

theorem block_bounds {k : ℕ} (i : Fin k) :
    (i.val / sfmBlockSize k) * sfmBlockSize k ≤ i.val ∧
    i.val < (i.val / sfmBlockSize k) * sfmBlockSize k +
      sfmBlockLen k ⟨i.val / sfmBlockSize k, div_block_lt i⟩ := by
  have hadd := toBlockOff_add i
  have hlt := (toBlockOff i).isLt
  omega

theorem block_end_le_k {k : ℕ} (b : Fin (sfmNumBlocks k)) :
    b.val * sfmBlockSize k + sfmBlockLen k b ≤ k := by
  have := blockStart_lt b; unfold sfmBlockLen; omega

theorem sum_sfmBlockLen {k : ℕ} (hk : 1 ≤ k) :
    (∑ b : Fin (sfmNumBlocks k), sfmBlockLen k b) = k := by
  set B := sfmBlockSize k
  set m := sfmNumBlocks k
  have hB := sfmBlockSize_pos k
  have hm_cov : k ≤ m * B := by
    have hlt : k + B - 1 < (m + 1) * B := by
      dsimp only [m, sfmNumBlocks]
      exact (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
    have : (m + 1) * B = m * B + B := by ring
    omega
  -- Telescoping sum: `∑ b < m, (min k ((b+1)*B) - min k (b*B)) = min k (m*B) - min k 0 = k`
  have htele : ∀ r ≤ m, (∑ b ∈ Finset.range r, (min k ((b + 1) * B) - min k (b * B))) = min k (r * B) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega)]
      have hmono : min k (r * B) ≤ min k ((r + 1) * B) := by
        apply min_le_min (le_refl k)
        exact Nat.mul_le_mul_right B (by omega)
      omega
  have h1 : (∑ b : Fin m, sfmBlockLen k b) =
      ∑ b ∈ Finset.range m, (min k ((b + 1) * B) - min k (b * B)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => min k ((b + 1) * B) - min k (b * B)) m]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hlt : b.val * B < k := blockStart_lt b
    unfold sfmBlockLen
    change min k ((b.val + 1) * B) - b.val * B = min k ((b.val + 1) * B) - min k (b.val * B)
    rw [min_eq_right (le_of_lt hlt)]
  rw [h1, htele m (le_refl _), min_eq_left hm_cov]

/-- Lower cut set induced by global `cuts` inside block `b`. -/
def blockLowerCuts (k : ℕ) (cuts : Finset ℕ) (b : Fin (sfmNumBlocks k)) : Finset ℕ :=
  let B := sfmBlockSize k
  (cuts.filter (fun c => b.val * B < c ∧ c < b.val * B + sfmBlockLen k b)).image (fun c => c - b.val * B)

theorem blockLowerCuts_valid {k : ℕ} (cuts : Finset ℕ) (b : Fin (sfmNumBlocks k)) :
    ValidCuts (sfmBlockLen k b) (blockLowerCuts k cuts b) := by
  intro c hc
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hc
  have ⟨_, h1, h2⟩ := Finset.mem_filter.mp hg
  omega

/-- Upper cut set on `Fin (sfmNumBlocks k)`: cut at `c ∈ {1, ..., k' - 1}` iff
either `c * B ∈ cuts` or one of the neighboring blocks `c - 1` or `c` is split internally. -/
def blockUpperCuts (k : ℕ) (cuts : Finset ℕ) : Finset ℕ :=
  let B := sfmBlockSize k
  let k' := sfmNumBlocks k
  (Finset.Ico 1 k').filter (fun c =>
    c * B ∈ cuts ∨
    (∃ h1 : c - 1 < k', (blockLowerCuts k cuts ⟨c - 1, h1⟩).Nonempty) ∨
    (∃ h2 : c < k', (blockLowerCuts k cuts ⟨c, h2⟩).Nonempty))

theorem blockUpperCuts_valid (k : ℕ) (cuts : Finset ℕ) :
    ValidCuts (sfmNumBlocks k) (blockUpperCuts k cuts) := by
  intro c hc
  exact Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1

/-- Local keys of block `b`. -/
def blockLocalKeys {k : ℕ} (keys : Fin k → WithTop ℝ) (b : Fin (sfmNumBlocks k)) :
    Fin (sfmBlockLen k b) → WithTop ℝ :=
  fun off => keys ⟨b.val * sfmBlockSize k + off.val, by
    have := off.isLt; unfold sfmBlockLen at this; omega⟩

/-- Shift a local `KeyEntry` in block `b` to its global `KeyEntry k`. -/
def shiftKeyEntry {k : ℕ} (b : Fin (sfmNumBlocks k)) (e : KeyEntry (sfmBlockLen k b)) : KeyEntry k :=
  ⟨e.key, ⟨b.val * sfmBlockSize k + e.idx.val, by
    have := e.idx.isLt; unfold sfmBlockLen at this; omega⟩⟩

theorem shiftKeyEntry_le_iff {k : ℕ} (b : Fin (sfmNumBlocks k))
    (e₁ e₂ : KeyEntry (sfmBlockLen k b)) :
    shiftKeyEntry b e₁ ≤ shiftKeyEntry b e₂ ↔ e₁ ≤ e₂ := by
  simp only [KeyEntry.le_iff, shiftKeyEntry, Fin.le_def]
  constructor <;> rintro (h | ⟨hk, hi⟩)
  · exact Or.inl h
  · exact Or.inr ⟨hk, by omega⟩
  · exact Or.inl h
  · exact Or.inr ⟨hk, by omega⟩

theorem rangeMin_block_shift {k : ℕ} (keys : Fin k → WithTop ℝ) (b : Fin (sfmNumBlocks k))
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi ≤ sfmBlockLen k b) :
    shiftKeyEntry b (rangeMin (blockLocalKeys keys b) lo hi hlo hhi) =
      rangeMin keys (b.val * sfmBlockSize k + lo) (b.val * sfmBlockSize k + hi)
        (by omega) (by have := blockStart_lt b; unfold sfmBlockLen at hhi; omega) := by
  apply rangeMin_unique
  · intro j hj1 hj2
    let off : Fin (sfmBlockLen k b) := ⟨j.val - b.val * sfmBlockSize k, by omega⟩
    have hj_eq : (⟨keys j, j⟩ : KeyEntry k) = shiftKeyEntry b ⟨blockLocalKeys keys b off, off⟩ := by
      simp only [shiftKeyEntry, blockLocalKeys, off]
      have hidx : b.val * sfmBlockSize k + (j.val - b.val * sfmBlockSize k) = j.val := by omega
      congr 1
      · congr 1; ext; exact hidx.symm
      · ext; exact hidx.symm
    rw [hj_eq, shiftKeyEntry_le_iff]
    exact rangeMin_le (blockLocalKeys keys b) hlo hhi off (by dsimp [off]; omega) (by dsimp [off]; omega)
  · obtain ⟨off, hoff1, hoff2, heq⟩ := rangeMin_mem (blockLocalKeys keys b) hlo hhi
    let j : Fin k := ⟨b.val * sfmBlockSize k + off.val, by have := off.isLt; have := block_end_le_k b; omega⟩
    refine ⟨j, by dsimp [j]; omega, by dsimp [j]; omega, ?_⟩
    rw [heq]; rfl

/-- Exact minimum entry of a whole block `b`. -/
noncomputable def wholeBlockMin {k : ℕ} (keys : Fin k → WithTop ℝ) (b : Fin (sfmNumBlocks k)) :
    KeyEntry k :=
  rangeMin keys (b.val * sfmBlockSize k) (b.val * sfmBlockSize k + sfmBlockLen k b)
    (by have := sfmBlockLen_pos b; omega) (block_end_le_k b)

/-- Upper proxy keys: each block `b` has proxy key `(wholeBlockMin keys b).key`. -/
noncomputable def upperProxyKeys {k : ℕ} (keys : Fin k → WithTop ℝ) :
    Fin (sfmNumBlocks k) → WithTop ℝ :=
  fun b => (wholeBlockMin keys b).key

/-- **Proxy Tie-Breaking Theorem**: Taking the lexicographic minimum of
`upperProxyKeys` over blocks `[b1, b2)` and returning `wholeBlockMin` of the
winning block equals the exact global `rangeMin` over `[b1 * B, min k (b2 * B))`! -/
theorem upperProxy_rangeMin {k : ℕ} (keys : Fin k → WithTop ℝ)
    {b1 b2 : ℕ} (hb1 : b1 < b2) (hb2 : b2 ≤ sfmNumBlocks k) :
    let B := sfmBlockSize k
    let uMin := rangeMin (upperProxyKeys keys) b1 b2 hb1 hb2
    wholeBlockMin keys uMin.idx =
      rangeMin keys (b1 * B) (min k (b2 * B))
        (by
          have hlt : b1 * B < k := blockStart_lt ⟨b1, lt_of_lt_of_le hb1 hb2⟩
          have hpos := sfmBlockSize_pos k
          have : b1 * B < b2 * B := Nat.mul_lt_mul_of_pos_right hb1 hpos
          omega)
        (min_le_left _ _) := by
  set B := sfmBlockSize k
  set uMin := rangeMin (upperProxyKeys keys) b1 b2 hb1 hb2
  have hBpos := sfmBlockSize_pos k
  obtain ⟨bw, hbw1, hbw2, hbw_eq⟩ := rangeMin_mem (upperProxyKeys keys) hb1 hb2
  have hidx_eq : uMin.idx = bw := by dsimp only [uMin]; rw [hbw_eq]
  dsimp only
  rw [hidx_eq]
  apply rangeMin_unique
  · intro j hj1 hj2
    let bj : Fin (sfmNumBlocks k) := ⟨j.val / B, div_block_lt j⟩
    have hbj1 : b1 ≤ bj.val := by
      dsimp only [bj]
      exact (Nat.le_div_iff_mul_le hBpos).mpr hj1
    have hbj2 : bj.val < b2 := by
      dsimp only [bj]
      have : j.val < b2 * B := lt_of_lt_of_le hj2 (min_le_right _ _)
      exact (Nat.div_lt_iff_lt_mul hBpos).mpr this
    have hj_in_bj : bj.val * B ≤ j.val ∧ j.val < bj.val * B + sfmBlockLen k bj :=
      block_bounds j
    have hle_bj : wholeBlockMin keys bj ≤ ⟨keys j, j⟩ :=
      rangeMin_le keys _ _ j hj_in_bj.1 hj_in_bj.2
    have hle_u : (⟨upperProxyKeys keys bw, bw⟩ : KeyEntry (sfmNumBlocks k)) ≤ ⟨upperProxyKeys keys bj, bj⟩ := by
      rw [← hbw_eq]; exact rangeMin_le (upperProxyKeys keys) hb1 hb2 bj hbj1 hbj2
    -- Show `wholeBlockMin keys bw ≤ wholeBlockMin keys bj`
    have hwb_le : wholeBlockMin keys bw ≤ wholeBlockMin keys bj := by
      rw [KeyEntry.le_iff] at hle_u ⊢
      rcases hle_u with hlt | ⟨heq, hbi⟩
      · exact Or.inl hlt
      · rcases eq_or_lt_of_le hbi with rfl | hblt
        · exact Or.inr ⟨heq, le_refl _⟩
        · refine Or.inr ⟨heq, ?_⟩
          obtain ⟨iw, hiw1, hiw2, hweq⟩ := rangeMin_mem keys (lo := bw.val * B)
            (hi := bw.val * B + sfmBlockLen k bw) (by have := sfmBlockLen_pos bw; omega)
            (block_end_le_k bw)
          obtain ⟨ij, hij1, hij2, hjeq⟩ := rangeMin_mem keys (lo := bj.val * B)
            (hi := bj.val * B + sfmBlockLen k bj) (by have := sfmBlockLen_pos bj; omega)
            (block_end_le_k bj)
          have h1 : (wholeBlockMin keys bw).idx = iw := by unfold wholeBlockMin; rw [hweq]
          have h2 : (wholeBlockMin keys bj).idx = ij := by unfold wholeBlockMin; rw [hjeq]
          rw [h1, h2, Fin.le_def]
          have hbw_len := sfmBlockLen_le bw
          have hmul : (bw.val + 1) * B ≤ bj.val * B := Nat.mul_le_mul_right B hblt
          have : (bw.val + 1) * B = bw.val * B + B := by ring
          dsimp only [B] at *
          omega
    exact le_trans hwb_le hle_bj
  · obtain ⟨iw, hiw1, hiw2, hweq⟩ := rangeMin_mem keys (lo := bw.val * B)
      (hi := bw.val * B + sfmBlockLen k bw) (by have := sfmBlockLen_pos bw; omega)
      (block_end_le_k bw)
    refine ⟨iw, ?_, ?_, hweq⟩
    · have : b1 * B ≤ bw.val * B := Nat.mul_le_mul_right B hbw1
      dsimp only [B] at *; omega
    · have hlen : bw.val * B + sfmBlockLen k bw ≤ min k ((bw.val + 1) * B) := by
        have := block_end_le_k bw
        have := sfmBlockLen_le bw
        have : (bw.val + 1) * B = bw.val * B + B := by ring
        dsimp only [B] at *; omega
      have hmul : (bw.val + 1) * B ≤ b2 * B := Nat.mul_le_mul_right B hbw2
      dsimp only [B] at *; omega

/-- State of one blocking level wrapping `Lower : SFMFamily` with dyadic `upper` (Lemma 3.11). -/
structure BlockedState (Lower : SFMFamily) (k : ℕ) (hk : 1 ≤ k) where
  keys : Fin k → WithTop ℝ
  cuts : Finset ℕ
  isSplitBlock : Fin (sfmNumBlocks k) → Bool
  lower : (b : Fin (sfmNumBlocks k)) → Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b)
  blockMinEntry : Fin (sfmNumBlocks k) → KeyEntry k
  upper : dyadicSFM.State (sfmNumBlocks k) (sfmNumBlocks_pos hk)
  ownerOfLower : Fin (sfmNumBlocks k) → ℕ → ℕ
  ownerOfUpper : ℕ → ℕ
  ownerHi : ℕ → ℕ
  ownerMin : ℕ → KeyEntry k

/-- Invariant for one blocking level `BlockedState Lower k hk`. -/
def BlockedValid (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ) : Prop :=
  let B := sfmBlockSize k
  st.keys = keys ∧
  st.cuts = cuts ∧
  (∀ b : Fin (sfmNumBlocks k),
    (st.isSplitBlock b = true ↔ (blockLowerCuts k cuts b).Nonempty) ∧
    Lower.Valid (st.lower b) (blockLocalKeys keys b) (blockLowerCuts k cuts b) ∧
    (st.isSplitBlock b = false → st.blockMinEntry b = wholeBlockMin keys b)) ∧
  dyadicSFM.Valid st.upper (upperProxyKeys keys) (blockUpperCuts k cuts) ∧
  (∀ i : Fin k,
    let b : Fin (sfmNumBlocks k) := ⟨i.val / B, div_block_lt i⟩
    let off : Fin (sfmBlockLen k b) := toBlockOff i
    let lo := intervalLo cuts i.val
    let hi := intervalHi k cuts i.val i.isLt
    (if st.isSplitBlock b then st.ownerOfLower b (intervalLo (blockLowerCuts k cuts b) off.val)
     else st.ownerOfUpper (intervalLo (blockUpperCuts k cuts) b.val)) = lo ∧
    st.ownerHi lo = hi ∧
    st.ownerMin lo = specFindMin keys cuts i)

/-- Per-split overhead constant paid at one blocking level. -/
noncomputable def blockedSplitOverhead (Lower : SFMFamily) : ℕ :=
  60 + 5 * Lower.descCost + 4 * Lower.findCost + 4 * dyadicSFM.descCost + 4 * dyadicSFM.findCost

/-- Remaining amortized budget of a `BlockedState`. -/
noncomputable def blockedRemCost (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) : ℕ :=
  blockedSplitOverhead Lower * (k - 1 - st.cuts.card) +
    dyadicSFM.remCost st.upper +
    ∑ b : Fin (sfmNumBlocks k), Lower.remCost (st.lower b)

/-- Lookup the owner interval ID (`= intervalLo cuts i`) in `O(1)` ops. -/
noncomputable def blockedLookupOwner (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (i : Fin k) : Comp ℕ :=
  let B := sfmBlockSize k
  let b : Fin (sfmNumBlocks k) := ⟨i.val / B, div_block_lt i⟩
  let off : Fin (sfmBlockLen k b) := toBlockOff i
  Comp.bind (Comp.emit .arrayRead (st.isSplitBlock b)) fun sp =>
  if sp then
    Comp.bind (Lower.descId (st.lower b) off) fun ld =>
    Comp.emit .arrayRead (st.ownerOfLower b ld)
  else
    Comp.bind (dyadicSFM.descId st.upper b) fun ud =>
    Comp.emit .arrayRead (st.ownerOfUpper ud)

private theorem blockedLookupOwner_val (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ) (i : Fin k)
    (hval : BlockedValid Lower st keys cuts) :
    (blockedLookupOwner Lower st i).val = intervalLo cuts i.val := by
  obtain ⟨hkeys, hcuts, hblks, hup, hi_spec⟩ := hval
  subst hkeys; subst hcuts
  unfold blockedLookupOwner
  rw [sfm_bind_emit_val]
  have hs := hi_spec i
  by_cases hsp : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = true
  · simp only [hsp, ↓reduceIte, Comp.bind_val', Comp.emit_val]
    rw [(Lower.descId_spec (st.lower _) _ _ (toBlockOff i) (blockLowerCuts_valid st.cuts _) (hblks _).2.1).1]
    simpa [hsp] using hs.1
  · have hsp_f : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = false := by
      cases h : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ <;> simp_all
    simp only [hsp_f, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
    rw [(dyadicSFM.descId_spec st.upper _ _ ⟨i.val / sfmBlockSize k, div_block_lt i⟩ (blockUpperCuts_valid k st.cuts) hup).1]
    simpa [hsp_f] using hs.1

private theorem blockedLookupOwner_cost (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ) (i : Fin k)
    (hval : BlockedValid Lower st keys cuts) :
    (blockedLookupOwner Lower st i).cost ≤ 3 + max Lower.descCost dyadicSFM.descCost := by
  obtain ⟨hkeys, hcuts, hblks, hup, _⟩ := hval
  subst hkeys; subst hcuts
  unfold blockedLookupOwner
  rw [sfm_bind_emit_cost]
  by_cases hsp : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = true
  · simp only [hsp, ↓reduceIte, Comp.bind_cost', Comp.emit_cost]
    have := (Lower.descId_spec (st.lower _) _ _ (toBlockOff i) (blockLowerCuts_valid st.cuts _) (hblks _).2.1).2
    omega
  · have hsp_f : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = false := by
      cases h : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ <;> simp_all
    simp only [hsp_f, Bool.false_eq_true, ↓reduceIte, Comp.bind_cost', Comp.emit_cost]
    have := (dyadicSFM.descId_spec st.upper _ _ ⟨i.val / sfmBlockSize k, div_block_lt i⟩ (blockUpperCuts_valid k st.cuts) hup).2
    omega

/-- `O(1)` minimum query on `BlockedState`. -/
noncomputable def blockedFindMin (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (i : Fin k) : Comp (KeyEntry k) :=
  Comp.bind (blockedLookupOwner Lower st i) fun oid =>
  Comp.emit .arrayRead (st.ownerMin oid)

/-- `O(1)` key decrease on `BlockedState` (updates lower, whole-block proxy if
applicable, and refreshes the owner's minimum). -/
noncomputable def blockedDecrease (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (i : Fin k) (val : WithTop ℝ) :
    Comp (BlockedState Lower k hk) :=
  let B := sfmBlockSize k
  let b : Fin (sfmNumBlocks k) := ⟨i.val / B, div_block_lt i⟩
  let off : Fin (sfmBlockLen k b) := toBlockOff i
  Comp.bind (Comp.emit .arrayRead (st.keys i)) fun oldK =>
  Comp.bind (KeyEntry.compWithTopMin oldK val) fun newK =>
  Comp.bind (Comp.emit .arrayWrite (Function.update st.keys i newK)) fun keys' =>
  Comp.bind (Lower.decrease (st.lower b) off val) fun lowB' =>
  let lower' : (b' : Fin (sfmNumBlocks k)) → Lower.State (sfmBlockLen k b') (sfmBlockLen_pos b') :=
    fun b' => if h : b' = b then h ▸ lowB' else st.lower b'
  Comp.bind (dyadicSFM.decrease st.upper b val) fun upper' =>
  Comp.bind (Comp.emit .arrayRead (st.isSplitBlock b)) fun sp =>
  Comp.bind (if sp then
      Comp.pure st.blockMinEntry
    else
      Comp.bind (Comp.emit .arrayRead (st.blockMinEntry b)) fun curBM =>
      Comp.bind (KeyEntry.compMin curBM ⟨val, i⟩) fun newBM =>
      Comp.pure (Function.update st.blockMinEntry b newBM)) fun bm' =>
  Comp.bind (blockedLookupOwner Lower st i) fun oid =>
  Comp.bind (Comp.emit .arrayRead (st.ownerMin oid)) fun oldOM =>
  Comp.bind (KeyEntry.compMin oldOM ⟨val, i⟩) fun newOM =>
  Comp.emit .arrayWrite {
    st with
    keys := keys'
    lower := lower'
    blockMinEntry := bm'
    upper := upper'
    ownerMin := Function.update st.ownerMin oid newOM
  }

/-- Initialize all lower blocks sequentially, accumulating their `Comp` traces. -/
private def initLowerBlocksAux (Lower : SFMFamily) {k : ℕ} (keys : Fin k → WithTop ℝ) :
    (m : ℕ) → (hm : m ≤ sfmNumBlocks k) →
    Comp ((b : Fin (sfmNumBlocks k)) → b.val < m → Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b))
  | 0, _ => Comp.pure (fun _ h => absurd h (Nat.not_lt_zero _))
  | m + 1, hm =>
    Comp.bind (initLowerBlocksAux Lower keys m (by omega)) fun prev =>
    let bm : Fin (sfmNumBlocks k) := ⟨m, hm⟩
    Comp.bind (Lower.init (hk := sfmBlockLen_pos bm) (blockLocalKeys keys bm)) fun stM =>
    Comp.pure (fun b hb =>
      if hlt : b.val < m then prev b hlt
      else
        have heq : b = bm := by ext; dsimp [bm]; omega
        heq ▸ stM)

private theorem initLowerBlocksAux_spec (Lower : SFMFamily) {k : ℕ} (keys : Fin k → WithTop ℝ) :
    ∀ (m : ℕ) (hm : m ≤ sfmNumBlocks k),
      let res := initLowerBlocksAux Lower keys m hm
      (∀ (b : Fin (sfmNumBlocks k)) (hb : b.val < m),
        res.val b hb = (Lower.init (hk := sfmBlockLen_pos b) (blockLocalKeys keys b)).val) ∧
      res.cost = ∑ b ∈ Finset.univ.filter (fun b : Fin (sfmNumBlocks k) => b.val < m),
        (Lower.init (hk := sfmBlockLen_pos b) (blockLocalKeys keys b)).cost
  | 0, _ => by simp [initLowerBlocksAux]
  | m + 1, hm => by
    have ⟨hval, hcost⟩ := initLowerBlocksAux_spec Lower keys m (by omega)
    unfold initLowerBlocksAux
    simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, add_zero]
    constructor
    · intro b hb
      by_cases hlt : b.val < m
      · simp only [hlt, ↓reduceDIte]; exact hval b hlt
      · have heq : b = ⟨m, hm⟩ := by ext; dsimp; omega
        subst heq; simp
    · rw [hcost]
      have hset : Finset.univ.filter (fun b : Fin (sfmNumBlocks k) => b.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun b : Fin (sfmNumBlocks k) => b.val < m)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hlt : b.val < m; exact Or.inr hlt; exact Or.inl (by ext; dsimp; omega)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt hlt
      have hnot : (⟨m, hm⟩ : Fin (sfmNumBlocks k)) ∉
          Finset.univ.filter (fun b : Fin (sfmNumBlocks k) => b.val < m) := by simp
      rw [hset, Finset.sum_insert hnot, add_comm]

/-- Initialize `BlockedState Lower k hk` in `O(k) + upper.init + ∑ lower.init` ops. -/
/- Materialize each lower block's minimum by executing its query and storing
its shifted original-record identifier. -/
private noncomputable def queryLowerBlockMinima (Lower:SFMFamily) {k:ℕ}
    (lower:(b:Fin (sfmNumBlocks k))→Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b)) :
    List (Fin (sfmNumBlocks k))→(Fin (sfmNumBlocks k)→KeyEntry k)→
      Comp (Fin (sfmNumBlocks k)→KeyEntry k)
  | [],out=>Comp.pure out
  | b::rest,out=>
    Comp.bind (Comp.emit .arrayRead (lower b)) fun block=>
    Comp.bind (Lower.findMin block ⟨0,sfmBlockLen_pos b⟩) fun entry=>
    Comp.bind (Comp.emit .arrayWrite (Function.update out b (shiftKeyEntry b entry))) fun next=>
      queryLowerBlockMinima Lower lower rest next

private theorem queryLowerBlockMinima_val (Lower:SFMFamily) {k:ℕ}
    (lower:(b:Fin (sfmNumBlocks k))→Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b))
    (blocks:List (Fin (sfmNumBlocks k))) (out:Fin (sfmNumBlocks k)→KeyEntry k)
    (b:Fin (sfmNumBlocks k)) :
    (queryLowerBlockMinima Lower lower blocks out).val b=
      if b∈blocks then shiftKeyEntry b (Lower.findMin (lower b) ⟨0,sfmBlockLen_pos b⟩).val else out b := by
  induction blocks generalizing out with
  | nil=>simp [queryLowerBlockMinima]
  | cons c rest ih=>
    simp only [queryLowerBlockMinima,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm:b∈rest
    · simp [hm]
    · by_cases he:b=c
      · subst c;simp [hm,Function.update_self]
      · simp [hm,he,Function.update_of_ne he]

private theorem queryLowerBlockMinima_cost (Lower:SFMFamily) {k:ℕ}
    (lower:(b:Fin (sfmNumBlocks k))→Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b))
    (hb:∀b,(Lower.findMin (lower b) ⟨0,sfmBlockLen_pos b⟩).cost≤Lower.findCost)
    (blocks:List (Fin (sfmNumBlocks k))) (out:Fin (sfmNumBlocks k)→KeyEntry k) :
    (queryLowerBlockMinima Lower lower blocks out).cost≤(Lower.findCost+2)*blocks.length := by
  induction blocks generalizing out with
  | nil=>simp [queryLowerBlockMinima]
  | cons b rest ih=>
    have h:=hb b
    have hr:=ih (Function.update out b (shiftKeyEntry b (Lower.findMin (lower b) ⟨0,sfmBlockLen_pos b⟩).val))
    simp only [queryLowerBlockMinima,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,
      List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private noncomputable def buildLowerBlockMinima (Lower:SFMFamily) {k:ℕ} (hk:1≤k)
    (lower:(b:Fin (sfmNumBlocks k))→Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b)) :
    Comp (Fin (sfmNumBlocks k)→KeyEntry k) :=
  queryLowerBlockMinima Lower lower (List.finRange (sfmNumBlocks k))
    (fun _=>⟨⊤,⟨0,by omega⟩⟩)

@[simp] private theorem buildLowerBlockMinima_val (Lower:SFMFamily) {k:ℕ} (hk:1≤k)
    (lower:(b:Fin (sfmNumBlocks k))→Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b)) :
    (buildLowerBlockMinima Lower hk lower).val=
      fun b=>shiftKeyEntry b (Lower.findMin (lower b) ⟨0,sfmBlockLen_pos b⟩).val := by
  funext b
  simp [buildLowerBlockMinima,queryLowerBlockMinima_val]

private theorem buildLowerBlockMinima_cost (Lower:SFMFamily) {k:ℕ} (hk:1≤k)
    (lower:(b:Fin (sfmNumBlocks k))→Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b))
    (hb:∀b,(Lower.findMin (lower b) ⟨0,sfmBlockLen_pos b⟩).cost≤Lower.findCost) :
    (buildLowerBlockMinima Lower hk lower).cost≤sfmNumBlocks k*(Lower.findCost+2) := by
  have h:=queryLowerBlockMinima_cost Lower lower hb (List.finRange (sfmNumBlocks k))
    (fun _=>⟨⊤,⟨0,by omega⟩⟩)
  simpa only [buildLowerBlockMinima,List.length_finRange,Nat.mul_comm] using h

private theorem initializedLowerBlockMinima_cost (Lower:SFMFamily) {k:ℕ} (hk:1≤k) (keys:Fin k→WithTop ℝ) :
    (buildLowerBlockMinima Lower hk
      (fun b=>(initLowerBlocksAux Lower keys (sfmNumBlocks k) (le_refl _)).val b b.isLt)).cost≤
      sfmNumBlocks k*(Lower.findCost+2) := by
  apply buildLowerBlockMinima_cost
  intro b
  have he:=(initLowerBlocksAux_spec Lower keys (sfmNumBlocks k) (le_refl _)).1 b b.isLt
  rw [he]
  exact (Lower.findMin_spec _ (blockLocalKeys keys b) ∅ ⟨0,sfmBlockLen_pos b⟩
    (validCuts_empty _) (Lower.init_valid (blockLocalKeys keys b))).2

noncomputable def blockedInit (Lower : SFMFamily) {k : ℕ} (hk : 1 ≤ k)
    (keys : Fin k → WithTop ℝ) : Comp (BlockedState Lower k hk) :=
  let k' := sfmNumBlocks k
  have hk' := sfmNumBlocks_pos hk
  Comp.bind (initLowerBlocksAux Lower keys k' (le_refl _)) fun lowerAux =>
  let lower : (b : Fin k') → Lower.State (sfmBlockLen k b) (sfmBlockLen_pos b) :=
    fun b => lowerAux b b.isLt
  Comp.bind (buildLowerBlockMinima Lower hk lower) fun blockMinEntry =>
  let proxyKeys : Fin k' → WithTop ℝ := fun b => (blockMinEntry b).key
  Comp.bind (dyadicSFM.init (k := k') (hk := hk') proxyKeys) fun upper =>
  Comp.bind (dyadicSFM.findMin upper ⟨0, hk'⟩) fun uMin =>
  Comp.bind (Comp.emit .arrayRead (blockMinEntry uMin.idx)) fun minAll =>
  Comp.bind (dyadicSFM.descId upper ⟨0, hk'⟩) fun ud0 =>
  Comp.emitN .arrayWrite (2 * k' + 4) {
    keys := keys
    cuts := ∅
    isSplitBlock := fun _ => false
    lower := lower
    blockMinEntry := blockMinEntry
    upper := upper
    ownerOfLower := fun _ _ => 0
    ownerOfUpper := Function.update (fun _ => 0) ud0 0
    ownerHi := Function.update (fun _ => k) 0 k
    ownerMin := Function.update (fun _ => minAll) 0 minAll
  }

/-- Helper: register one newly formed interval `[l, r)` (`0 ≤ l < r ≤ k`) in a
`BlockedState`, updating the owner pointers of its at most 3 pieces (left proper
fragment, middle whole-block run, right proper fragment) and computing its
minimum in `O(1)` calls to `Lower` and `dyadicSFM`. -/
noncomputable def registerBlockedInterval (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (l r : ℕ) (hlr : l < r) (hrk : r ≤ k) :
    Comp (BlockedState Lower k hk) :=
  let B := sfmBlockSize k
  let k' := sfmNumBlocks k
  let lFin : Fin k := ⟨l, by omega⟩
  let rPrevFin : Fin k := ⟨r - 1, by omega⟩
  let bL : Fin k' := ⟨l / B, div_block_lt lFin⟩
  let bR : Fin k' := ⟨(r - 1) / B, div_block_lt rPrevFin⟩
  let offL : Fin (sfmBlockLen k bL) := toBlockOff lFin
  let offR : Fin (sfmBlockLen k bR) := toBlockOff rPrevFin
  Comp.bind (Comp.emit .arrayRead (st.isSplitBlock bL)) fun spL =>
  Comp.bind (Comp.emit .arrayRead (st.isSplitBlock bR)) fun spR =>
  -- Piece 1: Left proper fragment (when `spL = true`)
  Comp.bind (if spL then
      Comp.bind (Lower.descId (st.lower bL) offL) fun ldL =>
      Comp.bind (Lower.findMin (st.lower bL) offL) fun mL =>
      Comp.emit .arrayWrite (Function.update st.ownerOfLower bL (Function.update (st.ownerOfLower bL) ldL l), some (shiftKeyEntry bL mL))
    else Comp.pure (st.ownerOfLower, none)) fun ⟨oL1, mL?⟩ =>
  -- Piece 2: Right proper fragment (when `spR = true` and `bR ≠ bL`)
  Comp.bind (if spR && decide (bR ≠ bL) then
      Comp.bind (Lower.descId (st.lower bR) offR) fun ldR =>
      Comp.bind (Lower.findMin (st.lower bR) offR) fun mR =>
      Comp.emit .arrayWrite (Function.update oL1 bR (Function.update (oL1 bR) ldR l), some (shiftKeyEntry bR mR))
    else Comp.pure (oL1, none)) fun ⟨oL2, mR?⟩ =>
  -- Piece 3: Middle whole-block run `[firstWhole, endWhole)`
  let firstWhole := if spL then bL.val + 1 else bL.val
  let endWhole := if spR then bR.val else bR.val + 1
  Comp.bind (if hmid : firstWhole < endWhole ∧ firstWhole < k' then
      let bW : Fin k' := ⟨firstWhole, hmid.2⟩
      Comp.bind (dyadicSFM.descId st.upper bW) fun ud =>
      Comp.bind (dyadicSFM.findMin st.upper bW) fun uMin =>
      Comp.bind (Comp.emit .arrayRead (st.blockMinEntry uMin.idx)) fun mW =>
      Comp.emit .arrayWrite (Function.update st.ownerOfUpper ud l, some mW)
    else Comp.pure (st.ownerOfUpper, none)) fun ⟨oU', mW?⟩ =>
  -- Combine the at most 3 piece minima (at least one is `some`)
  let defaultE : KeyEntry k := ⟨st.keys lFin, lFin⟩
  let combineOpt : Option (KeyEntry k) → Option (KeyEntry k) → Comp (Option (KeyEntry k)) :=
    fun a b => match a, b with
      | none, x => Comp.pure x
      | x, none => Comp.pure x
      | some x, some y => Comp.bind (KeyEntry.compMin x y) fun m => Comp.pure (some m)
  Comp.bind (combineOpt mL? mW?) fun mLW? =>
  Comp.bind (combineOpt mLW? mR?) fun mAll? =>
  let minAll := mAll?.getD defaultE
  Comp.emit .arrayWrite {
    st with
    ownerOfLower := oL2
    ownerOfUpper := oU'
    ownerHi := Function.update st.ownerHi l r
    ownerMin := Function.update st.ownerMin l minAll
  }

/-- Middle step of `blockedSplit`: updates `cuts`, `lower`, `isSplitBlock`, and `upper`
before re-registering the two new intervals `[lo, pos)` and `[pos, hi)`. -/
private noncomputable def blockedSplitMid (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (pos : Fin k) (lo hi : ℕ) : Comp (BlockedState Lower k hk) :=
  let B := sfmBlockSize k
  let k' := sfmNumBlocks k
  let b : Fin k' := ⟨pos.val / B, div_block_lt pos⟩
  let off : Fin (sfmBlockLen k b) := toBlockOff pos
  let offVal := off.val
  if hoff0 : offVal = 0 then
    if hb0 : 0 < b.val then
      let bPrev : Fin k' := ⟨b.val - 1, by omega⟩
      Comp.bind (Comp.emit .arrayRead (st.isSplitBlock bPrev)) fun spPrev =>
      Comp.bind (Comp.emit .arrayRead (st.isSplitBlock b)) fun spCur =>
      if !spPrev && !spCur then
        Comp.bind (dyadicSFM.split st.upper b) fun upper' =>
        Comp.pure { st with cuts := insert pos.val st.cuts, upper := upper' }
      else
        Comp.pure { st with cuts := insert pos.val st.cuts }
    else Comp.pure { st with cuts := insert pos.val st.cuts }
  else
    Comp.bind (Lower.split (st.lower b) off) fun lowB' =>
    let lower' : (b' : Fin k') → Lower.State (sfmBlockLen k b') (sfmBlockLen_pos b') :=
      fun b' => if h : b' = b then h ▸ lowB' else st.lower b'
    Comp.bind (Comp.emit .arrayRead (st.isSplitBlock b)) fun wasSplit =>
    if wasSplit then
      Comp.pure { st with cuts := insert pos.val st.cuts, lower := lower' }
    else
      let sp' := Function.update st.isSplitBlock b true
      Comp.bind (if hL : 0 < b.val ∧ lo < b.val * B then
          let bPrev : Fin k' := ⟨b.val - 1, by omega⟩
          Comp.bind (Comp.emit .arrayRead (st.isSplitBlock bPrev)) fun spPrev =>
          if !spPrev then dyadicSFM.split st.upper b else Comp.pure st.upper
        else Comp.pure st.upper) fun upper1 =>
      Comp.bind (if hR : b.val + 1 < k' ∧ (b.val + 1) * B < hi then
          let bNext : Fin k' := ⟨b.val + 1, hR.1⟩
          Comp.bind (Comp.emit .arrayRead (st.isSplitBlock bNext)) fun spNext =>
          if !spNext then dyadicSFM.split upper1 bNext else Comp.pure upper1
        else Comp.pure upper1) fun upper2 =>
      Comp.pure {
        st with
        cuts := insert pos.val st.cuts
        isSplitBlock := sp'
        lower := lower'
        upper := upper2
      }

/-- Split the live interval containing `pos` at `pos` in `BlockedState` (Lemma 3.11). -/
noncomputable def blockedSplit (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (pos : Fin k) : Comp (BlockedState Lower k hk) :=
  Comp.bind (blockedLookupOwner Lower st pos) fun lo =>
  Comp.bind (Comp.emit .arrayRead (st.ownerHi lo)) fun hi =>
  Comp.bind (blockedSplitMid Lower st pos lo hi) fun stMid =>
  if hbounds : lo < pos.val ∧ pos.val < hi ∧ hi ≤ k then
    Comp.bind (registerBlockedInterval Lower stMid lo pos.val hbounds.1 (le_of_lt pos.isLt)) fun st1 =>
    registerBlockedInterval Lower st1 pos.val hi hbounds.2.1 hbounds.2.2
  else Comp.pure stMid

/-! ### Helper Lemmas for Blocking Correctness & Cost -/

private theorem blockLowerCuts_empty {k : ℕ} (b : Fin (sfmNumBlocks k)) :
    blockLowerCuts k ∅ b = ∅ := by
  simp [blockLowerCuts]

private theorem blockUpperCuts_empty (k : ℕ) : blockUpperCuts k ∅ = ∅ := by
  ext c
  simp [blockUpperCuts, blockLowerCuts]

private theorem sfmBlockSize_mono : Monotone sfmBlockSize := by
  intro a b hab
  unfold sfmBlockSize
  exact max_le_max (le_refl 2) (Nat.clog_mono_right 2 (by omega))

private theorem id_le_two_pow_sfm (x : ℕ) : x ≤ 2 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
    rw [pow_succ]; omega

private theorem dyadic_upper_budget_le {k : ℕ} (hk : 1 ≤ k) :
    sfmNumBlocks k * dyadicSFM.budgetPerElem (sfmNumBlocks k) ≤ 320 * k := by
  set B := sfmBlockSize k
  set k' := sfmNumBlocks k
  have hBpos : 0 < B := sfmBlockSize_pos k
  have hk'_le : k' ≤ k := sfmNumBlocks_le hk
  have hclog_le : Nat.clog 2 k' ≤ B := by
    calc Nat.clog 2 k' ≤ Nat.clog 2 (k + 1) := Nat.clog_mono_right 2 (by omega)
      _ ≤ B := le_max_right _ _
  have hk'B : k' * B ≤ k + B - 1 := Nat.div_mul_le_self (k + B - 1) B
  have hB_le : B ≤ 2 * k := by
    have hclog : Nat.clog 2 (k + 1) ≤ k + 1 :=
      Nat.clog_le_of_le_pow (id_le_two_pow_sfm (k + 1))
    dsimp only [B, sfmBlockSize]
    omega
  dsimp only [dyadicSFM,specDyadicSFM]
  have hk'B' : k' * B ≤ k + B := le_trans hk'B (Nat.sub_le _ 1)
  have h1 : k' * (1 + Nat.clog 2 k') ≤ k' * (1 + B) := Nat.mul_le_mul_left k' (by omega)
  have h2 : k' * (1 + B) = k' + k' * B := by ring
  nlinarith

/-- Lower interval endpoints inside a block `b` match the intersection of the
global live interval with `[b * B, b * B + sfmBlockLen k b)`. -/
private theorem lower_interval_eq {k : ℕ} (cuts : Finset ℕ) (b : Fin (sfmNumBlocks k))
    (off : Fin (sfmBlockLen k b)) :
    let g := b.val * sfmBlockSize k + off.val
    have hg : g < k := by have := off.isLt; have := block_end_le_k b; omega
    let lo := intervalLo cuts g
    let hi := intervalHi k cuts g hg
    b.val * sfmBlockSize k + intervalLo (blockLowerCuts k cuts b) off.val = max (b.val * sfmBlockSize k) lo ∧
    b.val * sfmBlockSize k + intervalHi (sfmBlockLen k b) (blockLowerCuts k cuts b) off.val off.isLt =
      min (b.val * sfmBlockSize k + sfmBlockLen k b) hi := by
  dsimp only
  set g := b.val * sfmBlockSize k + off.val
  have hg : g < k := by have := off.isLt; have := block_end_le_k b; omega
  have hbend : b.val * sfmBlockSize k + sfmBlockLen k b ≤ k := block_end_le_k b
  set lo := intervalLo cuts g
  set hi := intervalHi k cuts g hg
  have hlo_le : lo ≤ g := intervalLo_le cuts g
  have hhi_gt : g < hi := lt_intervalHi k cuts g hg
  constructor
  · have htarget : intervalLo (blockLowerCuts k cuts b) off.val = max (b.val * sfmBlockSize k) lo - b.val * sfmBlockSize k := by
      apply intervalLo_eq_of_bounds (by omega)
      · by_cases hbl : lo ≤ b.val * sfmBlockSize k
        · left; omega
        · right
          rcases intervalLo_mem cuts g with h0 | hmem
          · omega
          · refine Finset.mem_image.mpr ⟨lo, Finset.mem_filter.mpr ⟨hmem, by omega, by have := off.isLt; omega⟩, ?_⟩
            omega
      · intro c hc ⟨hc1, hc2⟩
        obtain ⟨cg, hcg, rfl⟩ := Finset.mem_image.mp hc
        have ⟨hcg_mem, hcg1, hcg2⟩ := Finset.mem_filter.mp hcg
        exact no_cut_inside k cuts g hg cg hcg_mem ⟨by omega, by omega⟩
    rw [htarget]; omega
  · have htarget : intervalHi (sfmBlockLen k b) (blockLowerCuts k cuts b) off.val off.isLt =
        min (b.val * sfmBlockSize k + sfmBlockLen k b) hi - b.val * sfmBlockSize k := by
      apply intervalHi_eq_of_bounds off.isLt (by omega) (by omega)
      · by_cases hbh : b.val * sfmBlockSize k + sfmBlockLen k b ≤ hi
        · left; omega
        · right
          rcases intervalHi_mem k cuts g hg with hk' | hmem
          · omega
          · refine Finset.mem_image.mpr ⟨hi, Finset.mem_filter.mpr ⟨hmem, by omega, by omega⟩, ?_⟩
            omega
      · intro c hc ⟨hc1, hc2⟩
        obtain ⟨cg, hcg, rfl⟩ := Finset.mem_image.mp hc
        have ⟨hcg_mem, hcg1, hcg2⟩ := Finset.mem_filter.mp hcg
        exact no_cut_inside k cuts g hg cg hcg_mem ⟨by omega, by omega⟩
    rw [htarget]; omega

/-- Upper interval endpoints of any whole block `b` inside a live interval `[l, r)`
are `[firstWhole, endWhole)`. -/
private theorem upper_interval_of_whole {k : ℕ} (cuts : Finset ℕ)
    {l r : ℕ} (hlr : l < r) (hrk : r ≤ k)
    (hl_mem : l = 0 ∨ l ∈ cuts) (hr_mem : r = k ∨ r ∈ cuts)
    (hno : ∀ c ∈ cuts, ¬ (l < c ∧ c < r)) :
    let k' := sfmNumBlocks k
    let bL : Fin k' := ⟨l / sfmBlockSize k, div_block_lt ⟨l, by omega⟩⟩
    let bR : Fin k' := ⟨(r - 1) / sfmBlockSize k, div_block_lt ⟨r - 1, by omega⟩⟩
    let spL := decide (blockLowerCuts k cuts bL).Nonempty
    let spR := decide (blockLowerCuts k cuts bR).Nonempty
    let firstWhole := if spL then bL.val + 1 else bL.val
    let endWhole := if spR then bR.val else bR.val + 1
    (¬ (blockLowerCuts k cuts bL).Nonempty → l = bL.val * sfmBlockSize k) ∧
    (¬ (blockLowerCuts k cuts bR).Nonempty → r = min k ((bR.val + 1) * sfmBlockSize k)) ∧
    (∀ b : Fin k', firstWhole ≤ b.val → b.val < endWhole →
      ¬ (blockLowerCuts k cuts b).Nonempty ∧
      intervalLo (blockUpperCuts k cuts) b.val = firstWhole ∧
      intervalHi k' (blockUpperCuts k cuts) b.val b.isLt = endWhole) := by
  set k' := sfmNumBlocks k
  have hBpos := sfmBlockSize_pos k
  set bL : Fin k' := ⟨l / sfmBlockSize k, div_block_lt ⟨l, by omega⟩⟩
  set bR : Fin k' := ⟨(r - 1) / sfmBlockSize k, div_block_lt ⟨r - 1, by omega⟩⟩
  have hbL_le_bR : bL.val ≤ bR.val := Nat.div_le_div_right (by omega)
  have hbL_bounds : bL.val * sfmBlockSize k ≤ l ∧ l < bL.val * sfmBlockSize k + sfmBlockLen k bL :=
    block_bounds ⟨l, by omega⟩
  have hbR_bounds : bR.val * sfmBlockSize k ≤ r - 1 ∧ r - 1 < bR.val * sfmBlockSize k + sfmBlockLen k bR :=
    block_bounds ⟨r - 1, by omega⟩
  have hwholeL : ¬ (blockLowerCuts k cuts bL).Nonempty → l = bL.val * sfmBlockSize k := by
    intro hne
    rcases hl_mem with h0 | hl_in
    · subst h0; simp [bL]
    · by_contra hneq
      apply hne
      exact ⟨l - bL.val * sfmBlockSize k, Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl_in, by omega, hbL_bounds.2⟩, rfl⟩⟩
  have hwholeR : ¬ (blockLowerCuts k cuts bR).Nonempty → r = min k ((bR.val + 1) * sfmBlockSize k) := by
    intro hne
    have hR_start := blockStart_lt bR
    have hr_le_end : r ≤ min k ((bR.val + 1) * sfmBlockSize k) := by unfold sfmBlockLen at hbR_bounds; omega
    rcases hr_mem with hk' | hr_in
    · subst hk'; omega
    · by_contra hneq
      apply hne
      have hr_lt_end : r < bR.val * sfmBlockSize k + sfmBlockLen k bR := by unfold sfmBlockLen; omega
      exact ⟨r - bR.val * sfmBlockSize k, Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr_in, by omega, hr_lt_end⟩, rfl⟩⟩
  refine ⟨hwholeL, hwholeR, ?_⟩
  set spL := decide (blockLowerCuts k cuts bL).Nonempty
  set spR := decide (blockLowerCuts k cuts bR).Nonempty
  set firstWhole := if spL then bL.val + 1 else bL.val
  set endWhole := if spR then bR.val else bR.val + 1
  -- Every block strictly inside `[firstWhole, endWhole)` is whole!
  have hmid_whole : ∀ b : Fin k', firstWhole ≤ b.val → b.val < endWhole → ¬ (blockLowerCuts k cuts b).Nonempty := by
    intro b hb1 hb2 hne
    obtain ⟨c, hc⟩ := hne
    obtain ⟨cg, hcg, rfl⟩ := Finset.mem_image.mp hc
    have ⟨hcg_mem, hcg1, hcg2⟩ := Finset.mem_filter.mp hcg
    have hl_le_cg : l < cg := by
      by_cases hspL : (blockLowerCuts k cuts bL).Nonempty
      · have : firstWhole = bL.val + 1 := by simp [firstWhole, spL, hspL]
        have h1 : (bL.val + 1) * sfmBlockSize k ≤ b.val * sfmBlockSize k := Nat.mul_le_mul_right _ (by omega)
        have : (bL.val + 1) * sfmBlockSize k = bL.val * sfmBlockSize k + sfmBlockSize k := by ring
        have := sfmBlockLen_le bL
        omega
      · have hle := hwholeL hspL
        have : firstWhole = bL.val := by simp [firstWhole, spL, hspL]
        have h1 : bL.val * sfmBlockSize k ≤ b.val * sfmBlockSize k := Nat.mul_le_mul_right _ (by omega)
        omega
    have hcg_lt_r : cg < r := by
      have hb_start := blockStart_lt b
      have hb_end_le : b.val * sfmBlockSize k + sfmBlockLen k b ≤ min k ((b.val + 1) * sfmBlockSize k) := by
        unfold sfmBlockLen
        have hlt_mul : b.val * sfmBlockSize k < (b.val + 1) * sfmBlockSize k := by
          have : (b.val + 1) * sfmBlockSize k = b.val * sfmBlockSize k + sfmBlockSize k := by ring
          omega
        omega
      by_cases hspR : (blockLowerCuts k cuts bR).Nonempty
      · have : endWhole = bR.val := by simp [endWhole, spR, hspR]
        have h1 : (b.val + 1) * sfmBlockSize k ≤ bR.val * sfmBlockSize k := Nat.mul_le_mul_right _ (by omega)
        omega
      · have hre := hwholeR hspR
        have : endWhole = bR.val + 1 := by simp [endWhole, spR, hspR]
        have h1 : (b.val + 1) * sfmBlockSize k ≤ (bR.val + 1) * sfmBlockSize k := Nat.mul_le_mul_right _ (by omega)
        omega
    exact hno cg hcg_mem ⟨hl_le_cg, hcg_lt_r⟩
  -- No upper cut strictly between `firstWhole` and `endWhole`
  have hno_upper : ∀ c ∈ blockUpperCuts k cuts, ¬ (firstWhole < c ∧ c < endWhole) := by
    intro c hc ⟨hc1, hc2⟩
    have ⟨hc_ico, hcond⟩ := Finset.mem_filter.mp hc
    have ⟨hc_ge1, hc_lt_k'⟩ := Finset.mem_Ico.mp hc_ico
    rcases hcond with hcut | ⟨h1, hne1⟩ | ⟨h2, hne2⟩
    · have hl_lt : l < c * sfmBlockSize k := by
        by_cases hspL : (blockLowerCuts k cuts bL).Nonempty
        · have : firstWhole = bL.val + 1 := by simp [firstWhole, spL, hspL]
          have h1 : (bL.val + 1) * sfmBlockSize k ≤ c * sfmBlockSize k := Nat.mul_le_mul_right _ (by omega)
          have : (bL.val + 1) * sfmBlockSize k = bL.val * sfmBlockSize k + sfmBlockSize k := by ring
          have := sfmBlockLen_le bL; omega
        · have hle := hwholeL hspL
          have : firstWhole = bL.val := by simp [firstWhole, spL, hspL]
          have h1 : bL.val * sfmBlockSize k < c * sfmBlockSize k := Nat.mul_lt_mul_of_pos_right (by omega) hBpos
          omega
      have hr_gt : c * sfmBlockSize k < r := by
        by_cases hspR : (blockLowerCuts k cuts bR).Nonempty
        · have : endWhole = bR.val := by simp [endWhole, spR, hspR]
          have h1 : c * sfmBlockSize k < bR.val * sfmBlockSize k := Nat.mul_lt_mul_of_pos_right (by omega) hBpos
          omega
        · have hre := hwholeR hspR
          have : endWhole = bR.val + 1 := by simp [endWhole, spR, hspR]
          have h1 : c * sfmBlockSize k < (bR.val + 1) * sfmBlockSize k := Nat.mul_lt_mul_of_pos_right (by omega) hBpos
          have h2 : c * sfmBlockSize k < k := blockStart_lt ⟨c, hc_lt_k'⟩
          omega
      exact hno (c * sfmBlockSize k) hcut ⟨hl_lt, hr_gt⟩
    · exact hmid_whole ⟨c - 1, h1⟩ (by dsimp; omega) (by dsimp; omega) hne1
    · exact hmid_whole ⟨c, h2⟩ (by dsimp; omega) (by dsimp; omega) hne2
  intro b hb1 hb2
  refine ⟨hmid_whole b hb1 hb2, ?_, ?_⟩
  · apply intervalLo_eq_of_bounds hb1
    · by_cases hf0 : firstWhole = 0
      · exact Or.inl hf0
      · right
        have hf_lt : firstWhole < k' := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hf_lt⟩, ?_⟩
        by_cases hspL : (blockLowerCuts k cuts bL).Nonempty
        · have hf_eq : firstWhole = bL.val + 1 := by simp [firstWhole, spL, hspL]
          right; left
          refine ⟨by omega, ?_⟩
          have heq : (⟨firstWhole - 1, by omega⟩ : Fin k') = bL := by ext; dsimp; omega
          rwa [heq]
        · have hf_eq : firstWhole = bL.val := by simp [firstWhole, spL, hspL]
          have hle := hwholeL hspL
          left
          rcases hl_mem with h0 | hmem
          · subst h0; simp [bL] at hf_eq; omega
          · rwa [hf_eq, ← hle]
    · intro c hc ⟨hc1, hc2⟩
      exact hno_upper c hc ⟨hc1, lt_of_le_of_lt hc2 hb2⟩
  · apply intervalHi_eq_of_bounds b.isLt hb2 (by dsimp only [endWhole]; split_ifs <;> omega)
    · by_cases hek : endWhole = k'
      · exact Or.inl hek
      · right
        have he_ge1 : 1 ≤ endWhole := by omega
        have he_lt : endWhole < k' := by
          have : endWhole ≤ k' := by dsimp only [endWhole]; split_ifs <;> omega
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he_ge1, he_lt⟩, ?_⟩
        by_cases hspR : (blockLowerCuts k cuts bR).Nonempty
        · have he_eq : endWhole = bR.val := by simp [endWhole, spR, hspR]
          right; right
          refine ⟨he_lt, ?_⟩
          have heq : (⟨endWhole, he_lt⟩ : Fin k') = bR := by ext; exact he_eq
          rwa [heq]
        · have he_eq : endWhole = bR.val + 1 := by simp [endWhole, spR, hspR]
          have hre := hwholeR hspR
          have hstart_lt : endWhole * sfmBlockSize k < k := blockStart_lt ⟨endWhole, he_lt⟩
          have hr_eq : r = endWhole * sfmBlockSize k := by rw [hre, ← he_eq]; exact min_eq_right (le_of_lt hstart_lt)
          left
          rcases hr_mem with hk' | hmem
          · omega
          · rwa [← hr_eq]
    · intro c hc ⟨hc1, hc2⟩
      exact hno_upper c hc ⟨lt_of_le_of_lt hb1 hc1, hc2⟩

/-- Cost bound for `registerBlockedInterval`. -/
private theorem registerBlockedInterval_cost_le (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (l r : ℕ) (hlr : l < r) (hrk : r ≤ k)
    (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ)
    (hlow : ∀ b : Fin (sfmNumBlocks k),
      Lower.Valid (st.lower b) (blockLocalKeys keys b) (blockLowerCuts k cuts b))
    (hup : dyadicSFM.Valid st.upper (upperProxyKeys keys) (blockUpperCuts k cuts)) :
    (registerBlockedInterval Lower st l r hlr hrk).cost ≤
      16 + 2 * Lower.descCost + 2 * Lower.findCost + dyadicSFM.descCost + dyadicSFM.findCost := by
  unfold registerBlockedInterval
  have hcomb : ∀ (a b : Option (KeyEntry k)),
      (match a, b with
        | none, x => Comp.pure x
        | x, none => Comp.pure x
        | some x, some y => Comp.bind (KeyEntry.compMin x y) fun m => Comp.pure (some m)).cost ≤ 4 := by
    intro a b
    cases a <;> cases b <;> simp [KeyEntry.compMin_cost]
  simp only [sfm_bind_emit_cost]
  simp only [Comp.bind_cost', Comp.emit_cost]
  set k' := sfmNumBlocks k
  set lFin : Fin k := ⟨l, by omega⟩
  set rPrevFin : Fin k := ⟨r - 1, by omega⟩
  set bL : Fin k' := ⟨l / sfmBlockSize k, div_block_lt lFin⟩
  set bR : Fin k' := ⟨(r - 1) / sfmBlockSize k, div_block_lt rPrevFin⟩
  have hc1 : (if st.isSplitBlock bL = true then
      Comp.bind (Lower.descId (st.lower bL) (toBlockOff lFin)) fun ldL =>
      Comp.bind (Lower.findMin (st.lower bL) (toBlockOff lFin)) fun mL =>
      Comp.emit Op.arrayWrite (Function.update st.ownerOfLower bL (Function.update (st.ownerOfLower bL) ldL l), some (shiftKeyEntry bL mL))
    else Comp.pure (st.ownerOfLower, none)).cost ≤ Lower.descCost + Lower.findCost + 1 := by
    split_ifs
    · simp only [Comp.bind_cost', Comp.emit_cost]
      have h1 := (Lower.descId_spec (st.lower bL) _ _ (toBlockOff lFin) (blockLowerCuts_valid cuts bL) (hlow bL)).2
      have h2 := (Lower.findMin_spec (st.lower bL) _ _ (toBlockOff lFin) (blockLowerCuts_valid cuts bL) (hlow bL)).2
      omega
    · simp
  have hc2 : ∀ (oL1 : Fin k' → ℕ → ℕ), (if (st.isSplitBlock bR && decide (bR ≠ bL)) = true then
      Comp.bind (Lower.descId (st.lower bR) (toBlockOff rPrevFin)) fun ldR =>
      Comp.bind (Lower.findMin (st.lower bR) (toBlockOff rPrevFin)) fun mR =>
      Comp.emit Op.arrayWrite (Function.update oL1 bR (Function.update (oL1 bR) ldR l), some (shiftKeyEntry bR mR))
    else Comp.pure (oL1, none)).cost ≤ Lower.descCost + Lower.findCost + 1 := by
    intro oL1
    split_ifs
    · simp only [Comp.bind_cost', Comp.emit_cost]
      have h1 := (Lower.descId_spec (st.lower bR) _ _ (toBlockOff rPrevFin) (blockLowerCuts_valid cuts bR) (hlow bR)).2
      have h2 := (Lower.findMin_spec (st.lower bR) _ _ (toBlockOff rPrevFin) (blockLowerCuts_valid cuts bR) (hlow bR)).2
      omega
    · simp
  have hc3 : (if hmid : (if st.isSplitBlock bL = true then bL.val + 1 else bL.val) <
        (if st.isSplitBlock bR = true then bR.val else bR.val + 1) ∧
        (if st.isSplitBlock bL = true then bL.val + 1 else bL.val) < k' then
      let bW : Fin k' := ⟨if st.isSplitBlock bL = true then bL.val + 1 else bL.val, hmid.2⟩
      Comp.bind (dyadicSFM.descId st.upper bW) fun ud =>
      Comp.bind (dyadicSFM.findMin st.upper bW) fun uMin =>
      Comp.bind (Comp.emit Op.arrayRead (st.blockMinEntry uMin.idx)) fun mW =>
      Comp.emit Op.arrayWrite (Function.update st.ownerOfUpper ud l, some mW)
    else Comp.pure (st.ownerOfUpper, none)).cost ≤ dyadicSFM.descCost + dyadicSFM.findCost + 2 := by
    by_cases hmid : (if st.isSplitBlock bL = true then bL.val + 1 else bL.val) <
        (if st.isSplitBlock bR = true then bR.val else bR.val + 1) ∧
        (if st.isSplitBlock bL = true then bL.val + 1 else bL.val) < k'
    · rw [dite_eq_left_of_eq_true (eq_true hmid)]
      simp only [Comp.bind_cost', Comp.emit_cost]
      have h1 := (dyadicSFM.descId_spec st.upper _ _ ⟨_, hmid.2⟩ (blockUpperCuts_valid k cuts) hup).2
      have h2 := (dyadicSFM.findMin_spec st.upper _ _ ⟨_, hmid.2⟩ (blockUpperCuts_valid k cuts) hup).2
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hmid)]; simp
  let p1 := if st.isSplitBlock bL = true then
      Comp.bind (Lower.descId (st.lower bL) (toBlockOff lFin)) fun ldL =>
      Comp.bind (Lower.findMin (st.lower bL) (toBlockOff lFin)) fun mL =>
      Comp.emit Op.arrayWrite (Function.update st.ownerOfLower bL (Function.update (st.ownerOfLower bL) ldL l), some (shiftKeyEntry bL mL))
    else Comp.pure (st.ownerOfLower, none)
  let p2 := if (st.isSplitBlock bR && decide (bR ≠ bL)) = true then
      Comp.bind (Lower.descId (st.lower bR) (toBlockOff rPrevFin)) fun ldR =>
      Comp.bind (Lower.findMin (st.lower bR) (toBlockOff rPrevFin)) fun mR =>
      Comp.emit Op.arrayWrite (Function.update p1.val.1 bR (Function.update (p1.val.1 bR) ldR l), some (shiftKeyEntry bR mR))
    else Comp.pure (p1.val.1, none)
  let p3 := if hmid : (if st.isSplitBlock bL = true then bL.val + 1 else bL.val) <
        (if st.isSplitBlock bR = true then bR.val else bR.val + 1) ∧
        (if st.isSplitBlock bL = true then bL.val + 1 else bL.val) < k' then
      let bW : Fin k' := ⟨if st.isSplitBlock bL = true then bL.val + 1 else bL.val, hmid.2⟩
      Comp.bind (dyadicSFM.descId st.upper bW) fun ud =>
      Comp.bind (dyadicSFM.findMin st.upper bW) fun uMin =>
      Comp.bind (Comp.emit Op.arrayRead (st.blockMinEntry uMin.idx)) fun mW =>
      Comp.emit Op.arrayWrite (Function.update st.ownerOfUpper ud l, some mW)
    else Comp.pure (st.ownerOfUpper, none)
  let c1 := match p1.val.2, p3.val.2 with
    | none, x => Comp.pure x
    | x, none => Comp.pure x
    | some x, some y => Comp.bind (KeyEntry.compMin x y) fun m => Comp.pure (some m)
  have h4 := hc2 p1.val.1
  have h5 := hcomb p1.val.2 p3.val.2
  have h6 := hcomb c1.val p2.val.2
  change 1 + (1 + (p1.cost + (p2.cost + (p3.cost + (c1.cost + ((match c1.val, p2.val.2 with
    | none, x => Comp.pure x
    | x, none => Comp.pure x
    | some x, some y => Comp.bind (KeyEntry.compMin x y) fun m => Comp.pure (some m)).cost + 1)))))) ≤ _
  have hc1' : p1.cost ≤ Lower.descCost + Lower.findCost + 1 := hc1
  have h4' : p2.cost ≤ Lower.descCost + Lower.findCost + 1 := h4
  have hc3' : p3.cost ≤ dyadicSFM.descCost + dyadicSFM.findCost + 2 := hc3
  have h5' : c1.cost ≤ 4 := h5
  omega

set_option maxHeartbeats 600000 in
/-- Correctness of `registerBlockedInterval` on a live interval `[l, r)` of `cuts`:
preserves all owner pointers for intervals outside `[l, r)`, sets all pieces of
`[l, r)` to point to `l`, and stores `ownerHi l = r` and `ownerMin l = rangeMin keys l r`. -/
private theorem registerBlockedInterval_spec (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (keys : Fin k → WithTop ℝ) (cuts : Finset ℕ)
    (l r : ℕ) (hlr : l < r) (hrk : r ≤ k)
    (hl_mem : l = 0 ∨ l ∈ cuts) (hr_mem : r = k ∨ r ∈ cuts)
    (hno : ∀ c ∈ cuts, ¬ (l < c ∧ c < r))
    (hkeys : st.keys = keys) (hcuts : st.cuts = cuts)
    (hblks : ∀ b : Fin (sfmNumBlocks k),
      (st.isSplitBlock b = true ↔ (blockLowerCuts k cuts b).Nonempty) ∧
      Lower.Valid (st.lower b) (blockLocalKeys keys b) (blockLowerCuts k cuts b) ∧
      (st.isSplitBlock b = false → st.blockMinEntry b = wholeBlockMin keys b))
    (hup : dyadicSFM.Valid st.upper (upperProxyKeys keys) (blockUpperCuts k cuts)) :
    let st' := (registerBlockedInterval Lower st l r hlr hrk).val
    st'.keys = keys ∧ st'.cuts = cuts ∧ st'.isSplitBlock = st.isSplitBlock ∧
    st'.lower = st.lower ∧ st'.blockMinEntry = st.blockMinEntry ∧ st'.upper = st.upper ∧
    -- Every element in `[l, r)` now resolves to `l`, with exact `ownerHi l = r` and `ownerMin l = rangeMin keys l r`
    (∀ i : Fin k, l ≤ i.val → i.val < r →
      let b : Fin (sfmNumBlocks k) := ⟨i.val / sfmBlockSize k, div_block_lt i⟩
      let off : Fin (sfmBlockLen k b) := toBlockOff i
      (if st'.isSplitBlock b then st'.ownerOfLower b (intervalLo (blockLowerCuts k cuts b) off.val)
       else st'.ownerOfUpper (intervalLo (blockUpperCuts k cuts) b.val)) = l) ∧
    st'.ownerHi l = r ∧
    st'.ownerMin l = rangeMin keys l r hlr hrk ∧
    -- Every element outside `[l, r)` is completely untouched!
    (∀ i : Fin k, i.val < l ∨ r ≤ i.val →
      let b : Fin (sfmNumBlocks k) := ⟨i.val / sfmBlockSize k, div_block_lt i⟩
      let off : Fin (sfmBlockLen k b) := toBlockOff i
      (if st'.isSplitBlock b then st'.ownerOfLower b (intervalLo (blockLowerCuts k cuts b) off.val)
       else st'.ownerOfUpper (intervalLo (blockUpperCuts k cuts) b.val)) =
      (if st.isSplitBlock b then st.ownerOfLower b (intervalLo (blockLowerCuts k cuts b) off.val)
       else st.ownerOfUpper (intervalLo (blockUpperCuts k cuts) b.val)) ∧
      st'.ownerHi (intervalLo cuts i.val) = st.ownerHi (intervalLo cuts i.val) ∧
      st'.ownerMin (intervalLo cuts i.val) = st.ownerMin (intervalLo cuts i.val)) := by
  set k' := sfmNumBlocks k
  have hBpos := sfmBlockSize_pos k
  set lFin : Fin k := ⟨l, by omega⟩
  set rPrevFin : Fin k := ⟨r - 1, by omega⟩
  set bL : Fin k' := ⟨l / sfmBlockSize k, div_block_lt lFin⟩
  set bR : Fin k' := ⟨(r - 1) / sfmBlockSize k, div_block_lt rPrevFin⟩
  have hbL_le_bR : bL.val ≤ bR.val := Nat.div_le_div_right (by omega)
  have hup_int := upper_interval_of_whole cuts hlr hrk hl_mem hr_mem hno
  let spL := st.isSplitBlock bL
  let spR := st.isSplitBlock bR
  have hspL_iff : spL = true ↔ (blockLowerCuts k cuts bL).Nonempty := (hblks bL).1
  have hspR_iff : spR = true ↔ (blockLowerCuts k cuts bR).Nonempty := (hblks bR).1
  have hspL_eq : spL = decide (blockLowerCuts k cuts bL).Nonempty := by
    apply Bool.eq_iff_iff.mpr; simpa using hspL_iff
  have hspR_eq : spR = decide (blockLowerCuts k cuts bR).Nonempty := by
    apply Bool.eq_iff_iff.mpr; simpa using hspR_iff
  let firstWhole := if spL then bL.val + 1 else bL.val
  let endWhole := if spR then bR.val else bR.val + 1
  have hfw_eq : firstWhole = if decide (blockLowerCuts k cuts bL).Nonempty then bL.val + 1 else bL.val := by
    simp [firstWhole, hspL_eq]
  have hew_eq : endWhole = if decide (blockLowerCuts k cuts bR).Nonempty then bR.val else bR.val + 1 := by
    simp [endWhole, hspR_eq]
  have hbL_bounds : bL.val * sfmBlockSize k ≤ l ∧ l < bL.val * sfmBlockSize k + sfmBlockLen k bL :=
    block_bounds lFin
  have hbR_bounds : bR.val * sfmBlockSize k ≤ r - 1 ∧ r - 1 < bR.val * sfmBlockSize k + sfmBlockLen k bR :=
    block_bounds rPrevFin
  set offL : Fin (sfmBlockLen k bL) := toBlockOff lFin
  set offR : Fin (sfmBlockLen k bR) := toBlockOff rPrevFin
  have hlo_l : intervalLo cuts l = l := intervalLo_eq_of_bounds (le_refl _) hl_mem (fun _ _ ⟨h1, h2⟩ => by omega)
  have hhi_l : intervalHi k cuts l (by omega) = r :=
    intervalHi_eq_of_bounds (by omega) hlr hrk hr_mem hno
  have hlo_r : intervalLo cuts (r - 1) = l :=
    intervalLo_eq_of_bounds (by omega) hl_mem (fun c hc ⟨h1, h2⟩ => hno c hc ⟨h1, by omega⟩)
  have hhi_r : intervalHi k cuts (r - 1) (by omega) = r :=
    intervalHi_eq_of_bounds (by omega) (by omega) hrk hr_mem (fun c hc ⟨h1, h2⟩ => hno c hc ⟨by omega, h2⟩)
  have hlowL := lower_interval_eq cuts bL offL
  have hlowR := lower_interval_eq cuts bR offR
  have hgL : bL.val * sfmBlockSize k + offL.val = l := toBlockOff_add lFin
  have hgR : bR.val * sfmBlockSize k + offR.val = r - 1 := toBlockOff_add rPrevFin
  -- Exact lower intervals for `offL` in `bL` and `offR` in `bR`
  have hldL_eq : intervalLo (blockLowerCuts k cuts bL) offL.val = l - bL.val * sfmBlockSize k := by
    have h1 := hlowL.1; simp only [hgL, hlo_l] at h1; omega
  have hhiL_eq : bL.val * sfmBlockSize k + intervalHi (sfmBlockLen k bL) (blockLowerCuts k cuts bL) offL.val offL.isLt =
      min (bL.val * sfmBlockSize k + sfmBlockLen k bL) r := by
    have h2 := hlowL.2; simp only [hgL, hhi_l] at h2; exact h2
  have hldR_eq : intervalLo (blockLowerCuts k cuts bR) offR.val = max (bR.val * sfmBlockSize k) l - bR.val * sfmBlockSize k := by
    have h1 := hlowR.1; simp only [hgR, hlo_r] at h1; omega
  have hhiR_eq : bR.val * sfmBlockSize k + intervalHi (sfmBlockLen k bR) (blockLowerCuts k cuts bR) offR.val offR.isLt = r := by
    have h2 := hlowR.2; simp only [hgR, hhi_r] at h2
    have hle : r ≤ bR.val * sfmBlockSize k + sfmBlockLen k bR := by omega
    rw [min_eq_right hle] at h2; exact h2
  -- Compute the three pieces' values
  have hdescL := (Lower.descId_spec (st.lower bL) _ _ offL (blockLowerCuts_valid cuts bL) (hblks bL).2.1).1
  have hfindL := (Lower.findMin_spec (st.lower bL) _ _ offL (blockLowerCuts_valid cuts bL) (hblks bL).2.1).1
  have hdescR := (Lower.descId_spec (st.lower bR) _ _ offR (blockLowerCuts_valid cuts bR) (hblks bR).2.1).1
  have hfindR := (Lower.findMin_spec (st.lower bR) _ _ offR (blockLowerCuts_valid cuts bR) (hblks bR).2.1).1
  -- Evaluate `shiftKeyEntry bL mL` and `shiftKeyEntry bR mR`
  have hmL_val : shiftKeyEntry bL (Lower.findMin (st.lower bL) offL).val =
      rangeMin keys l (min (bL.val * sfmBlockSize k + sfmBlockLen k bL) r) (by omega) (by omega) := by
    rw [hfindL]; unfold specFindMin
    rw [rangeMin_block_shift]
    congr 1; omega
  have hmR_val : bR ≠ bL → shiftKeyEntry bR (Lower.findMin (st.lower bR) offR).val =
      rangeMin keys (bR.val * sfmBlockSize k) r (by omega) hrk := by
    intro hne
    have hbL_lt_bR : bL.val < bR.val := by
      have : bL.val ≠ bR.val := fun h => hne (Fin.ext h.symm)
      omega
    have hl_le_bR : l ≤ bR.val * sfmBlockSize k := by
      have h1 : (bL.val + 1) * sfmBlockSize k ≤ bR.val * sfmBlockSize k := Nat.mul_le_mul_right _ hbL_lt_bR
      have : (bL.val + 1) * sfmBlockSize k = bL.val * sfmBlockSize k + sfmBlockSize k := by ring
      have := sfmBlockLen_le bL; omega
    rw [hfindR]; unfold specFindMin
    rw [rangeMin_block_shift]
    congr 1; omega
  -- Evaluate `mW` when `firstWhole < endWhole`
  have hmid_spec : ∀ (hmid : firstWhole < endWhole ∧ firstWhole < k'),
      let bW : Fin k' := ⟨firstWhole, hmid.2⟩
      (dyadicSFM.descId st.upper bW).val = firstWhole ∧
      st.blockMinEntry (dyadicSFM.findMin st.upper bW).val.idx =
        rangeMin keys (firstWhole * sfmBlockSize k) (min k (endWhole * sfmBlockSize k))
          (by
            have hlt : firstWhole * sfmBlockSize k < k := blockStart_lt bW
            have : firstWhole * sfmBlockSize k < endWhole * sfmBlockSize k := Nat.mul_lt_mul_of_pos_right hmid.1 hBpos
            omega)
          (min_le_left _ _) := by
    intro hmid
    set bW : Fin k' := ⟨firstWhole, hmid.2⟩
    have ⟨_, hloW, hhiW⟩ := hup_int.2.2 bW (by dsimp [bW]; rw [← hfw_eq]) (by dsimp [bW]; rw [← hew_eq]; exact hmid.1)
    have hdescW := (dyadicSFM.descId_spec st.upper _ _ bW (blockUpperCuts_valid k cuts) hup).1
    have hfindW := (dyadicSFM.findMin_spec st.upper _ _ bW (blockUpperCuts_valid k cuts) hup).1
    refine ⟨by rw [hdescW, hloW, ← hfw_eq], ?_⟩
    rw [hfindW]; unfold specFindMin
    have hloW' : intervalLo (blockUpperCuts k cuts) bW.val = firstWhole := by
      rw [hloW, ← hfw_eq]
    have hhiW' : intervalHi k' (blockUpperCuts k cuts) bW.val bW.isLt = endWhole := by
      rw [hhiW, ← hew_eq]
    have heW_le : endWhole ≤ k' := by dsimp [endWhole]; split_ifs <;> omega
    have huMin_eq : rangeMin (upperProxyKeys keys) (intervalLo (blockUpperCuts k cuts) bW.val)
        (intervalHi k' (blockUpperCuts k cuts) bW.val bW.isLt)
        (lt_of_le_of_lt (intervalLo_le _ _) (lt_intervalHi _ _ _ _))
        (intervalHi_le _ _ _ _) =
        rangeMin (upperProxyKeys keys) firstWhole endWhole hmid.1 heW_le :=
      rangeMin_congr (upperProxyKeys keys) _ _ _ _ hloW' hhiW'
    rw [huMin_eq]
    obtain ⟨bw, hbw1, hbw2, hbw_eq⟩ := rangeMin_mem (upperProxyKeys keys) hmid.1 heW_le
    have hidx_bw : (rangeMin (upperProxyKeys keys) firstWhole endWhole hmid.1 heW_le).idx = bw := by
      rw [hbw_eq]
    have hbw_whole : ¬ (blockLowerCuts k cuts bw).Nonempty :=
      (hup_int.2.2 bw (by rw [← hfw_eq]; exact hbw1) (by rw [← hew_eq]; exact hbw2)).1
    have hbw_sp : st.isSplitBlock bw = false := by
      cases h : st.isSplitBlock bw
      · rfl
      · exact absurd ((hblks bw).1.mp h) hbw_whole
    rw [hidx_bw, (hblks bw).2.2 hbw_sp, ← hidx_bw]
    exact upperProxy_rangeMin keys hmid.1 heW_le
  -- Now unfold `registerBlockedInterval` atomically to avoid breaking `Decidable` inside `if st'.isSplitBlock`
  have hst'_eq : (registerBlockedInterval Lower st l r hlr hrk).val =
      let p1 : (Fin k' → ℕ → ℕ) × Option (KeyEntry k) :=
        if spL then
          (Function.update st.ownerOfLower bL (Function.update (st.ownerOfLower bL) (Lower.descId (st.lower bL) offL).val l),
           some (shiftKeyEntry bL (Lower.findMin (st.lower bL) offL).val))
        else (st.ownerOfLower, none)
      let p2 : (Fin k' → ℕ → ℕ) × Option (KeyEntry k) :=
        if spR && decide (bR ≠ bL) then
          (Function.update p1.1 bR (Function.update (p1.1 bR) (Lower.descId (st.lower bR) offR).val l),
           some (shiftKeyEntry bR (Lower.findMin (st.lower bR) offR).val))
        else (p1.1, none)
      let p3 : (ℕ → ℕ) × Option (KeyEntry k) :=
        if hmid : firstWhole < endWhole ∧ firstWhole < k' then
          let bW : Fin k' := ⟨firstWhole, hmid.2⟩
          (Function.update st.ownerOfUpper (dyadicSFM.descId st.upper bW).val l,
           some (st.blockMinEntry (dyadicSFM.findMin st.upper bW).val.idx))
        else (st.ownerOfUpper, none)
      let combineOpt : Option (KeyEntry k) → Option (KeyEntry k) → Comp (Option (KeyEntry k)) :=
        fun a b => match a, b with
          | none, x => Comp.pure x
          | x, none => Comp.pure x
          | some x, some y => Comp.bind (KeyEntry.compMin x y) fun m => Comp.pure (some m)
      let mLW? := (combineOpt p1.2 p3.2).val
      let mAll? := (combineOpt mLW? p2.2).val
      { st with
        ownerOfLower := p2.1
        ownerOfUpper := p3.1
        ownerHi := Function.update st.ownerHi l r
        ownerMin := Function.update st.ownerMin l (mAll?.getD ⟨st.keys lFin, lFin⟩) } := by
    unfold registerBlockedInterval
    rw [sfm_bind_emit_val, sfm_bind_emit_val, Comp.bind_val', Comp.bind_val',
      Comp.bind_val', Comp.bind_val', Comp.bind_val', Comp.emit_val]
    simp only [apply_ite Comp.val, apply_dite Comp.val, Comp.bind_val', Comp.emit_val, Comp.pure_val]
    rfl
  dsimp only
  rw [hst'_eq]
  clear hst'_eq
  dsimp only
  refine ⟨hkeys, hcuts, rfl, rfl, rfl, rfl, ?_, by simp, ?_, ?_⟩
  · -- Part 1: Every `i ∈ [l, r)` maps to `l`
    clear hfindL hfindR hmL_val hmR_val
    intro i hi1 hi2
    let b : Fin (sfmNumBlocks k) := ⟨i.val / sfmBlockSize k, div_block_lt i⟩
    let off : Fin (sfmBlockLen k b) := toBlockOff i
    have hb_ge : bL.val ≤ b.val := Nat.div_le_div_right hi1
    have hb_le : b.val ≤ bR.val := Nat.div_le_div_right (by omega)
    have ⟨hlo_i, hhi_i⟩ := interval_eq_of_mem (cuts := cuts) (by omega : l < k) i.isLt (by rw [hlo_l]; exact hi1) (by rw [hhi_l]; exact hi2)
    rw [hlo_l] at hlo_i; rw [hhi_l] at hhi_i
    have hlow_i := lower_interval_eq cuts b off
    have hgi : b.val * sfmBlockSize k + off.val = i.val := toBlockOff_add i
    by_cases hsp : st.isSplitBlock b = true
    · have hsp' : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = true := hsp
      simp only [hsp', ↓reduceIte]
      have hne_b : (blockLowerCuts k cuts b).Nonempty := (hblks b).1.mp hsp
      -- `b` MUST be `bL` or `bR` (cannot be strictly between them, since middle blocks are whole!)
      by_cases hbeL : b = bL
      · have hbeL' : (⟨i.val / sfmBlockSize k, div_block_lt i⟩ : Fin (sfmNumBlocks k)) = bL := hbeL
        have hspL' : spL = true := by dsimp only [spL]; rw [← hbeL]; exact hsp
        have hld_eq : intervalLo (blockLowerCuts k cuts bL) (toBlockOff i).val = intervalLo (blockLowerCuts k cuts bL) offL.val := by
          have h1 := hlow_i.1; simp only [hgi, hlo_i] at h1
          have hcuts_eq : blockLowerCuts k cuts b = blockLowerCuts k cuts bL := congrArg (blockLowerCuts k cuts) hbeL
          have hb_val : b.val = bL.val := congrArg Fin.val hbeL
          rw [hcuts_eq, hb_val, max_eq_right hbL_bounds.1] at h1
          have hoff_eq : off.val = (toBlockOff i).val := rfl
          rw [hoff_eq] at h1
          rw [hldL_eq, ← h1, Nat.add_sub_cancel_left]
        by_cases hspR' : (spR && decide (bR ≠ bL)) = true
        · have hneLR : bL ≠ bR := Ne.symm (of_decide_eq_true ((Bool.and_eq_true _ _).mp hspR').2)
          simp only [hspL', hspR', ↓reduceIte, hbeL', Function.update_of_ne hneLR, Function.update_self, hdescL, hld_eq]
        · have hspR_f : (spR && decide (bR ≠ bL)) = false := Bool.eq_false_iff.mpr hspR'
          simp only [hspL', hspR_f, Bool.false_eq_true, ↓reduceIte, hbeL', Function.update_self, hdescL, hld_eq]
      · have hb_eq_bR : b = bR := by
          by_contra hneR
          have h1 : firstWhole ≤ b.val := by
            have : bL.val ≠ b.val := fun h => hbeL (Fin.ext h.symm)
            dsimp [firstWhole]; split_ifs <;> omega
          have h2 : b.val < endWhole := by
            have : b.val ≠ bR.val := fun h => hneR (Fin.ext h)
            dsimp [endWhole]; split_ifs <;> omega
          exact (hup_int.2.2 b (by rw [← hfw_eq]; exact h1) (by rw [← hew_eq]; exact h2)).1 hne_b
        have hb_eq_bR' : (⟨i.val / sfmBlockSize k, div_block_lt i⟩ : Fin (sfmNumBlocks k)) = bR := hb_eq_bR
        have hne_RL : bR ≠ bL := by rw [← hb_eq_bR]; exact hbeL
        have hspR' : spR = true := by dsimp only [spR]; rw [← hb_eq_bR]; exact hsp
        have hcondR : (spR && decide (bR ≠ bL)) = true := by simp [hspR', hne_RL]
        have hld_eq : intervalLo (blockLowerCuts k cuts bR) (toBlockOff i).val = intervalLo (blockLowerCuts k cuts bR) offR.val := by
          have h1 := hlow_i.1; simp only [hgi, hlo_i] at h1
          have hcuts_eq : blockLowerCuts k cuts b = blockLowerCuts k cuts bR := congrArg (blockLowerCuts k cuts) hb_eq_bR
          have hb_val : b.val = bR.val := congrArg Fin.val hb_eq_bR
          rw [hcuts_eq, hb_val] at h1
          have hoff_eq : off.val = (toBlockOff i).val := rfl
          rw [hoff_eq] at h1
          rw [hldR_eq, ← h1, Nat.add_sub_cancel_left]
        simp only [hcondR, ↓reduceIte, hb_eq_bR', Function.update_self, hdescR, hld_eq]
    · have hsp_f : st.isSplitBlock b = false := Bool.eq_false_iff.mpr hsp
      have hsp_f' : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = false := hsp_f
      simp only [hsp_f', Bool.false_eq_true, ↓reduceIte]
      have h1 : firstWhole ≤ b.val := by
        dsimp [firstWhole]; split_ifs with hspL'
        · have hne : b ≠ bL := fun h => by dsimp only [spL] at hspL'; rw [h] at hsp_f; rw [hsp_f] at hspL'; cases hspL'
          have : bL.val ≠ b.val := fun h => hne (Fin.ext h.symm)
          omega
        · exact hb_ge
      have h2 : b.val < endWhole := by
        dsimp [endWhole]; split_ifs with hspR'
        · have hne : b ≠ bR := fun h => by dsimp only [spR] at hspR'; rw [h] at hsp_f; rw [hsp_f] at hspR'; cases hspR'
          have : b.val ≠ bR.val := fun h => hne (Fin.ext h)
          omega
        · omega
      have hmid : firstWhole < endWhole ∧ firstWhole < k' := ⟨lt_of_le_of_lt h1 h2, lt_of_le_of_lt h1 b.isLt⟩
      have ⟨_, hlo_up, _⟩ := hup_int.2.2 b (by rw [← hfw_eq]; exact h1) (by rw [← hew_eq]; exact h2)
      have hlo_up' : intervalLo (blockUpperCuts k cuts) (i.val / sfmBlockSize k) = firstWhole := by
        rw [hfw_eq]; exact hlo_up
      have hdescW := (hmid_spec hmid).1
      simp only [hmid, and_self, ↓reduceDIte, hdescW, hlo_up', Function.update_self]
  · -- Part 2: `ownerMin l = rangeMin keys l r`
    simp only [Function.update_self]
    have hcomb_val : ∀ (a b : Option (KeyEntry k)),
        (match a, b with
          | none, x => Comp.pure x
          | x, none => Comp.pure x
          | some x, some y => Comp.bind (KeyEntry.compMin x y) fun m => Comp.pure (some m)).val =
        match a, b with
          | none, x => x
          | x, none => x
          | some x, some y => some (min x y) := by
      intro a b; cases a <;> cases b <;> simp [KeyEntry.compMin_val]
    set B := sfmBlockSize k
    have hr_le_bR : r ≤ bR.val * sfmBlockSize k + sfmBlockLen k bR := by
      rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le l) hlr))]
      exact hbR_bounds.2
    have hbR_lt_r : bR.val * B < r :=
      lt_of_le_of_lt hbR_bounds.1 (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le l) hlr) Nat.one_pos)
    -- Case split on `spL`, `spR`, and `bL = bR`
    by_cases hbe : bL = bR
    · -- Single block `bL = bR`
      have hne_f : decide (bR ≠ bL) = false := by simp [hbe]
      by_cases hspL' : spL = true
      · have hspR' : spR = true := by dsimp [spR]; rw [← hbe]; exact hspL'
        have hnoMid : ¬ (firstWhole < endWhole ∧ firstWhole < k') := by
          dsimp [firstWhole, endWhole]; simp [hspL', hspR', hbe]
        simp only [hspL', hspR', hne_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hnoMid, ↓reduceDIte]
        simp only [Comp.pure_val, Option.getD_some, hmL_val]
        have hmin_r : min (bL.val * sfmBlockSize k + sfmBlockLen k bL) r = r := by
          rw [hbe]; exact min_eq_right hr_le_bR
        exact rangeMin_congr keys _ _ _ _ rfl hmin_r
      · have hspL_f : spL = false := Bool.eq_false_iff.mpr hspL'
        have hspR_f : spR = false := by dsimp [spR]; rw [← hbe]; exact hspL_f
        have hmid : firstWhole < endWhole ∧ firstWhole < k' := by
          dsimp [firstWhole, endWhole]; simp [hspL_f, hspR_f, hbe]
        simp only [hspL_f, hspR_f, hne_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hmid, and_self, ↓reduceDIte]
        simp only [Comp.pure_val, Option.getD_some, (hmid_spec hmid).2]
        have hl_eq : firstWhole * sfmBlockSize k = l := by
          dsimp [firstWhole]; simp only [hspL_f, Bool.false_eq_true, ↓reduceIte]
          exact (hup_int.1 (fun h => by have := hspL_iff.mpr h; rw [hspL_f] at this; cases this)).symm
        have hr_eq : min k (endWhole * sfmBlockSize k) = r := by
          dsimp [endWhole]; simp only [hspR_f, Bool.false_eq_true, ↓reduceIte]
          exact (hup_int.2.1 (fun h => by have := hspR_iff.mpr h; rw [hspR_f] at this; cases this)).symm
        exact rangeMin_congr keys _ _ _ _ hl_eq hr_eq
    · -- Multiple blocks: `bL.val < bR.val`
      have hbL_lt : bL.val < bR.val := by
        have : bL.val ≠ bR.val := fun h => hbe (Fin.ext h)
        omega
      have hne_t : decide (bR ≠ bL) = true := decide_eq_true (Ne.symm hbe)
      have hmid_end_L : min (bL.val * B + sfmBlockLen k bL) r = (bL.val + 1) * B := by
        have h1 : (bL.val + 1) * B ≤ bR.val * B := Nat.mul_le_mul_right B hbL_lt
        have hRlt := blockStart_lt bR
        have h2 : (bL.val + 1) * B ≤ k := le_of_lt (lt_of_le_of_lt h1 hRlt)
        have h3 : bL.val * B + sfmBlockLen k bL = (bL.val + 1) * B := by
          unfold sfmBlockLen; dsimp only [B] at *; rw [min_eq_right h2]
          have : (bL.val + 1) * sfmBlockSize k = bL.val * sfmBlockSize k + sfmBlockSize k := by ring
          omega
        rw [h3]; exact min_eq_left (le_of_lt (lt_of_le_of_lt h1 hbR_lt_r))
      have hl_lt_bL1 : l < (bL.val + 1) * B := by
        have h1 : bL.val * B + sfmBlockLen k bL ≤ (bL.val + 1) * B := by
          have := sfmBlockLen_le bL
          have : (bL.val + 1) * B = bL.val * B + B := by ring
          dsimp only [B] at *; omega
        exact lt_of_lt_of_le hbL_bounds.2 h1
      have hl_lt_minL : l < min (bL.val * B + sfmBlockLen k bL) r := lt_min hbL_bounds.2 hlr
      have hminL_le_k : min (bL.val * B + sfmBlockLen k bL) r ≤ k := le_trans (min_le_right _ _) hrk
      have hbR_le_k : bR.val * B ≤ k := le_of_lt (blockStart_lt bR)
      have hbL1_le_k : (bL.val + 1) * B ≤ k := le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right B hbL_lt) (blockStart_lt bR))
      by_cases hspL' : spL = true <;> by_cases hspR' : spR = true
      · -- Both ends split
        by_cases hmid : firstWhole < endWhole ∧ firstWhole < k'
        · simp only [hspL', hspR', hne_t, Bool.and_true, ↓reduceIte, hmid, and_self, ↓reduceDIte]
          simp only [hcomb_val, Comp.bind_val', Comp.pure_val, KeyEntry.compMin_val, Option.getD_some,
            hmL_val, hmR_val (Ne.symm hbe), (hmid_spec hmid).2]
          have hf_eq : firstWhole = bL.val + 1 := by simp [firstWhole, hspL']
          have he_eq : endWhole = bR.val := by simp [endWhole, hspR']
          have hmin_e : min k (endWhole * B) = bR.val * B := by
            rw [he_eq]; exact min_eq_right (le_of_lt (blockStart_lt bR))
          have hlt2 : (bL.val + 1) * B < bR.val * B := by
            have : bL.val + 1 < bR.val := by rw [← hf_eq, ← he_eq]; exact hmid.1
            exact Nat.mul_lt_mul_of_pos_right this hBpos
          have hfw_lt_min : firstWhole * B < min k (endWhole * B) :=
            lt_min (blockStart_lt ⟨firstWhole, hmid.2⟩) (Nat.mul_lt_mul_of_pos_right hmid.1 hBpos)
          have hmerge1 : min (rangeMin keys l (min (bL.val * B + sfmBlockLen k bL) r) hl_lt_minL hminL_le_k)
              (rangeMin keys (firstWhole * B) (min k (endWhole * B)) hfw_lt_min (min_le_left _ _)) =
              rangeMin keys l (bR.val * B) (lt_trans hl_lt_bL1 hlt2) hbR_le_k := by
            have ha := rangeMin_congr keys hl_lt_minL hminL_le_k hl_lt_bL1 hbL1_le_k rfl hmid_end_L
            have hb := rangeMin_congr keys hfw_lt_min (min_le_left _ _) hlt2 hbR_le_k (by rw [hf_eq]) hmin_e
            rw [ha, hb, ← rangeMin_union keys hl_lt_bL1 hlt2 hbR_le_k]
          dsimp only [B] at hmerge1 hbR_lt_r hl_lt_bL1 hlt2
          rw [hmerge1, ← rangeMin_union keys (lt_trans hl_lt_bL1 hlt2) hbR_lt_r hrk]
        · -- Adjacent split blocks: `bR = bL + 1`, no whole blocks in between!
          have hbr_eq : bR.val = bL.val + 1 := by
            dsimp [firstWhole, endWhole] at hmid
            simp only [hspL', hspR', ↓reduceIte] at hmid
            have : bL.val + 1 < k' := lt_of_le_of_lt hbL_lt bR.isLt
            omega
          simp only [hspL', hspR', hne_t, Bool.and_true, ↓reduceIte, hmid, ↓reduceDIte]
          simp only [Comp.bind_val', Comp.pure_val, KeyEntry.compMin_val, Option.getD_some,
            hmL_val, hmR_val (Ne.symm hbe)]
          have hlt1 : l < bR.val * B := by rw [hbr_eq]; exact hl_lt_bL1
          have ha := rangeMin_congr keys hl_lt_minL hminL_le_k hlt1 hbR_le_k rfl (by rw [hmid_end_L, hbr_eq])
          dsimp only [B] at ha hlt1 hbR_lt_r
          rw [ha, ← rangeMin_union keys hlt1 hbR_lt_r hrk]
      · -- Left split, right whole: middle run `[bL + 1, bR + 1)`
        have hspR_f : spR = false := Bool.eq_false_iff.mpr hspR'
        have hmid : firstWhole < endWhole ∧ firstWhole < k' := by
          dsimp [firstWhole, endWhole]; simp [hspL', hspR_f]; exact ⟨by omega, lt_of_le_of_lt hbL_lt bR.isLt⟩
        simp only [hspL', hspR_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmid, and_self, ↓reduceDIte]
        simp only [hcomb_val, Comp.bind_val', Comp.pure_val, KeyEntry.compMin_val, Option.getD_some,
          hmL_val, (hmid_spec hmid).2]
        have hf_eq : firstWhole = bL.val + 1 := by simp [firstWhole, hspL']
        have hr_eq : min k (endWhole * B) = r := by
          dsimp [endWhole]; simp only [hspR_f, Bool.false_eq_true, ↓reduceIte]
          exact (hup_int.2.1 (fun h => by have := hspR_iff.mpr h; rw [hspR_f] at this; cases this)).symm
        have hlt2 : (bL.val + 1) * B < r := lt_of_le_of_lt (Nat.mul_le_mul_right B hbL_lt) hbR_lt_r
        have hfw_lt_min : firstWhole * B < min k (endWhole * B) :=
          lt_min (blockStart_lt ⟨firstWhole, hmid.2⟩) (Nat.mul_lt_mul_of_pos_right hmid.1 hBpos)
        have ha := rangeMin_congr keys hl_lt_minL hminL_le_k hl_lt_bL1 hbL1_le_k rfl hmid_end_L
        have hb := rangeMin_congr keys hfw_lt_min (min_le_left _ _) hlt2 hrk (by rw [hf_eq]) hr_eq
        dsimp only [B] at ha hb hl_lt_bL1 hlt2
        rw [ha, hb, ← rangeMin_union keys hl_lt_bL1 hlt2 hrk]
      · -- Left whole, right split: middle run `[bL, bR)`
        have hspL_f : spL = false := Bool.eq_false_iff.mpr hspL'
        have hmid : firstWhole < endWhole ∧ firstWhole < k' := by
          dsimp [firstWhole, endWhole]; simp [hspL_f, hspR']; exact hbL_lt
        simp only [hspL_f, hspR', hne_t, Bool.and_true, Bool.false_eq_true, ↓reduceIte, hmid, and_self, ↓reduceDIte]
        simp only [Comp.bind_val', Comp.pure_val, KeyEntry.compMin_val, Option.getD_some,
          hmR_val (Ne.symm hbe), (hmid_spec hmid).2]
        have hl_eq : firstWhole * B = l := by
          dsimp [firstWhole]; simp only [hspL_f, Bool.false_eq_true, ↓reduceIte]
          exact (hup_int.1 (fun h => by have := hspL_iff.mpr h; rw [hspL_f] at this; cases this)).symm
        have he_eq : endWhole = bR.val := by simp [endWhole, hspR']
        have hmin_e : min k (endWhole * B) = bR.val * B := by
          rw [he_eq]; exact min_eq_right (le_of_lt (blockStart_lt bR))
        have hlt1 : l < bR.val * B := by
          rw [← hl_eq]; dsimp [firstWhole]; simp only [hspL_f, Bool.false_eq_true, ↓reduceIte]
          exact Nat.mul_lt_mul_of_pos_right hbL_lt hBpos
        have hfw_lt_min : firstWhole * B < min k (endWhole * B) :=
          lt_min (blockStart_lt ⟨firstWhole, hmid.2⟩) (Nat.mul_lt_mul_of_pos_right hmid.1 hBpos)
        have ha := rangeMin_congr keys hfw_lt_min (min_le_left _ _) hlt1 hbR_le_k hl_eq hmin_e
        dsimp only [B] at ha hlt1 hbR_lt_r
        rw [ha, ← rangeMin_union keys hlt1 hbR_lt_r hrk]
      · -- Both ends whole: single whole run `[bL, bR + 1)`
        have hspL_f : spL = false := Bool.eq_false_iff.mpr hspL'
        have hspR_f : spR = false := Bool.eq_false_iff.mpr hspR'
        have hmid : firstWhole < endWhole ∧ firstWhole < k' := by
          dsimp [firstWhole, endWhole]; simp [hspL_f, hspR_f]; omega
        simp only [hspL_f, hspR_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hmid, and_self, ↓reduceDIte]
        simp only [Comp.pure_val, Option.getD_some, (hmid_spec hmid).2]
        have hl_eq : firstWhole * B = l := by
          dsimp [firstWhole]; simp only [hspL_f, Bool.false_eq_true, ↓reduceIte]
          exact (hup_int.1 (fun h => by have := hspL_iff.mpr h; rw [hspL_f] at this; cases this)).symm
        have hr_eq : min k (endWhole * B) = r := by
          dsimp [endWhole]; simp only [hspR_f, Bool.false_eq_true, ↓reduceIte]
          exact (hup_int.2.1 (fun h => by have := hspR_iff.mpr h; rw [hspR_f] at this; cases this)).symm
        exact rangeMin_congr keys _ _ _ _ hl_eq hr_eq
  · -- Part 3: Untouched elements outside `[l, r)`
    clear hfindL hfindR hmL_val hmR_val
    intro i hi_out
    let b : Fin (sfmNumBlocks k) := ⟨i.val / sfmBlockSize k, div_block_lt i⟩
    let off : Fin (sfmBlockLen k b) := toBlockOff i
    have hlo_ne_l : intervalLo cuts i.val ≠ l := by
      clear hmid_spec
      rcases hi_out with hil | hir
      · have := intervalLo_le cuts i.val; omega
      · rcases hr_mem with hk' | hmem
        · have := i.isLt; omega
        · have := le_intervalLo_of_mem hmem hir; omega
    have hhi_i_disj : intervalHi k cuts i.val i.isLt ≤ l ∨ r ≤ intervalLo cuts i.val := by
      clear hmid_spec
      rcases hi_out with hil | hir
      · left
        rcases hl_mem with h0 | hmem
        · omega
        · exact intervalHi_le_of_mem i.isLt hmem hil
      · right
        rcases hr_mem with hk' | hmem
        · have := i.isLt; omega
        · exact le_intervalLo_of_mem hmem hir
    refine ⟨?_, by simp [Function.update_of_ne hlo_ne_l], by simp [Function.update_of_ne hlo_ne_l]⟩
    have hlow_i := lower_interval_eq cuts b off
    have hgi : b.val * sfmBlockSize k + off.val = i.val := toBlockOff_add i
    by_cases hsp : st.isSplitBlock b = true
    · clear hmid_spec
      have hsp' : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = true := hsp
      simp only [hsp', ↓reduceIte, apply_ite Prod.fst]
      have hld_ne_L : b = bL → intervalLo (blockLowerCuts k cuts bL) (toBlockOff i).val ≠ intervalLo (blockLowerCuts k cuts bL) offL.val := by
        intro hbe
        have hcuts_eq : blockLowerCuts k cuts b = blockLowerCuts k cuts bL := congrArg (blockLowerCuts k cuts) hbe
        have hb_val : b.val = bL.val := congrArg Fin.val hbe
        have h1 := hlow_i.1; simp only [hgi] at h1
        have hoff_eq : off.val = (toBlockOff i).val := rfl
        rw [hcuts_eq, hb_val, hoff_eq] at h1
        have hgiL : bL.val * sfmBlockSize k + (toBlockOff i).val = i.val := by
          rw [← hb_val, ← hoff_eq]; exact hgi
        rw [hldL_eq]
        rcases hhi_i_disj with hle | hge
        · have hlt_i : i.val < intervalHi k cuts i.val i.isLt := lt_intervalHi k cuts i.val i.isLt
          have hlo_le : intervalLo (blockLowerCuts k cuts bL) (toBlockOff i).val ≤ (toBlockOff i).val :=
            intervalLo_le (blockLowerCuts k cuts bL) (toBlockOff i).val
          have hlt_l : bL.val * sfmBlockSize k + intervalLo (blockLowerCuts k cuts bL) (toBlockOff i).val < l := by
            calc bL.val * sfmBlockSize k + intervalLo (blockLowerCuts k cuts bL) (toBlockOff i).val
                ≤ bL.val * sfmBlockSize k + (toBlockOff i).val := Nat.add_le_add_left hlo_le _
              _ = i.val := hgiL
              _ < intervalHi k cuts i.val i.isLt := hlt_i
              _ ≤ l := hle
          intro heq
          have hadd : bL.val * sfmBlockSize k + (l - bL.val * sfmBlockSize k) = l := Nat.add_sub_of_le hbL_bounds.1
          rw [heq, hadd] at hlt_l
          exact Nat.lt_irrefl l hlt_l
        · have hge_r : r ≤ bL.val * sfmBlockSize k + intervalLo (blockLowerCuts k cuts bL) (toBlockOff i).val := by
            rw [h1]; exact le_trans hge (le_max_right _ _)
          intro heq
          have hadd : bL.val * sfmBlockSize k + (l - bL.val * sfmBlockSize k) = l := Nat.add_sub_of_le hbL_bounds.1
          rw [heq, hadd] at hge_r
          exact Nat.not_lt_of_ge hge_r hlr
      have hld_ne_R : b = bR → bR ≠ bL →
          intervalLo (blockLowerCuts k cuts bR) (toBlockOff i).val ≠ intervalLo (blockLowerCuts k cuts bR) offR.val := by
        intro hbe hneRL
        have hcuts_eq : blockLowerCuts k cuts b = blockLowerCuts k cuts bR := congrArg (blockLowerCuts k cuts) hbe
        have hb_val : b.val = bR.val := congrArg Fin.val hbe
        have hbL_lt : bL.val < bR.val := Nat.lt_of_le_of_ne hbL_le_bR (fun h => hneRL (Fin.ext h.symm))
        have hl_le_b : l ≤ bR.val * sfmBlockSize k := by
          have h1 : (bL.val + 1) * sfmBlockSize k ≤ bR.val * sfmBlockSize k := Nat.mul_le_mul_right _ hbL_lt
          have h2 : bL.val * sfmBlockSize k + sfmBlockLen k bL ≤ (bL.val + 1) * sfmBlockSize k := by
            have := sfmBlockLen_le bL
            have : (bL.val + 1) * sfmBlockSize k = bL.val * sfmBlockSize k + sfmBlockSize k := by ring
            omega
          exact le_of_lt (lt_of_lt_of_le hbL_bounds.2 (le_trans h2 h1))
        have h1 := hlow_i.1; simp only [hgi] at h1
        have hoff_eq : off.val = (toBlockOff i).val := rfl
        rw [hcuts_eq, hb_val, hoff_eq] at h1
        have hgiR : bR.val * sfmBlockSize k + (toBlockOff i).val = i.val := by
          rw [← hb_val, ← hoff_eq]; exact hgi
        rw [hldR_eq]
        rcases hhi_i_disj with hle | hge
        · exfalso
          have hi_lt_l : i.val < l := lt_of_lt_of_le (lt_intervalHi k cuts i.val i.isLt) hle
          have hbR_le_i : bR.val * sfmBlockSize k ≤ i.val := by rw [← hgiR]; exact Nat.le_add_right _ _
          exact Nat.not_lt_of_ge (le_trans hl_le_b hbR_le_i) hi_lt_l
        · have hge_r : r ≤ bR.val * sfmBlockSize k + intervalLo (blockLowerCuts k cuts bR) (toBlockOff i).val := by
            rw [h1]; exact le_trans hge (le_max_right _ _)
          intro heq
          have hmax_lt_r : max (bR.val * sfmBlockSize k) l < r :=
            max_lt (lt_of_le_of_lt hbR_bounds.1 (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le l) hlr) Nat.one_pos)) hlr
          have hadd : bR.val * sfmBlockSize k + (max (bR.val * sfmBlockSize k) l - bR.val * sfmBlockSize k) =
              max (bR.val * sfmBlockSize k) l := Nat.add_sub_of_le (le_max_left _ _)
          rw [heq, hadd] at hge_r
          exact Nat.not_lt_of_ge hge_r hmax_lt_r
      have hstep1 : ∀ (oL : Fin k' → ℕ → ℕ),
          (if (spR && decide (bR ≠ bL)) = true then
            Function.update oL bR (Function.update (oL bR) (Lower.descId (st.lower bR) offR).val l)
           else oL) ⟨i.val / sfmBlockSize k, div_block_lt i⟩
            (intervalLo (blockLowerCuts k cuts ⟨i.val / sfmBlockSize k, div_block_lt i⟩) (toBlockOff i).val) =
          oL ⟨i.val / sfmBlockSize k, div_block_lt i⟩
            (intervalLo (blockLowerCuts k cuts ⟨i.val / sfmBlockSize k, div_block_lt i⟩) (toBlockOff i).val) := by
        intro oL
        split_ifs with hc
        · by_cases hbe : b = bR
          · have hbe' : (⟨i.val / sfmBlockSize k, div_block_lt i⟩ : Fin (sfmNumBlocks k)) = bR := hbe
            have hneRL : bR ≠ bL := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
            have hcuts_eq : blockLowerCuts k cuts ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = blockLowerCuts k cuts bR :=
              congrArg (blockLowerCuts k cuts) hbe'
            have hfun1 : Function.update oL bR (Function.update (oL bR) (Lower.descId (st.lower bR) offR).val l)
                ⟨i.val / sfmBlockSize k, div_block_lt i⟩ =
                Function.update (oL bR) (Lower.descId (st.lower bR) offR).val l := by rw [hbe', Function.update_self]
            have hfun2 : oL ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = oL bR := congrArg oL hbe'
            rw [hcuts_eq, hfun1, hfun2, hdescR, Function.update_of_ne (hld_ne_R hbe hneRL)]
          · have hne' : (⟨i.val / sfmBlockSize k, div_block_lt i⟩ : Fin (sfmNumBlocks k)) ≠ bR := hbe
            rw [Function.update_of_ne hne']
        · rfl
      rw [hstep1]
      split_ifs with hcL
      · by_cases hbe : b = bL
        · have hbe' : (⟨i.val / sfmBlockSize k, div_block_lt i⟩ : Fin (sfmNumBlocks k)) = bL := hbe
          have hcuts_eq : blockLowerCuts k cuts ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = blockLowerCuts k cuts bL :=
            congrArg (blockLowerCuts k cuts) hbe'
          have hfun1 : Function.update st.ownerOfLower bL (Function.update (st.ownerOfLower bL) (Lower.descId (st.lower bL) offL).val l)
              ⟨i.val / sfmBlockSize k, div_block_lt i⟩ =
              Function.update (st.ownerOfLower bL) (Lower.descId (st.lower bL) offL).val l := by rw [hbe', Function.update_self]
          have hfun2 : st.ownerOfLower ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = st.ownerOfLower bL :=
            congrArg st.ownerOfLower hbe'
          rw [hcuts_eq, hfun1, hfun2, hdescL, Function.update_of_ne (hld_ne_L hbe)]
        · have hne' : (⟨i.val / sfmBlockSize k, div_block_lt i⟩ : Fin (sfmNumBlocks k)) ≠ bL := hbe
          rw [Function.update_of_ne hne']
      · rfl
    · have hsp_f : st.isSplitBlock b = false := Bool.eq_false_iff.mpr hsp
      have hsp_f' : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = false := hsp_f
      simp only [hsp_f', Bool.false_eq_true, ↓reduceIte, apply_dite Prod.fst]
      split_ifs with hmid
      · have hdescW := (hmid_spec hmid).1
        clear hmid_spec
        rw [hdescW]
        have hne_up : intervalLo (blockUpperCuts k cuts) (i.val / sfmBlockSize k) ≠ firstWhole := by
          -- Block `b` is whole and contains `i ∉ [l, r)`, so `b < firstWhole` or `endWhole ≤ b`!
          have hb_out : b.val < firstWhole ∨ endWhole ≤ b.val := by
            rcases hi_out with hil | hir
            · left
              have hle : b.val ≤ bL.val := Nat.div_le_div_right (le_of_lt hil)
              by_cases hspL' : spL = true
              · simp [firstWhole, hspL']; omega
              · have hspL_f : spL = false := Bool.eq_false_iff.mpr hspL'
                have hl_eq := hup_int.1 (fun h => by have := hspL_iff.mpr h; rw [hspL_f] at this; cases this)
                have hlt : b.val < bL.val := by
                  by_contra hge; push Not at hge
                  have hbeq : b.val = bL.val := Nat.le_antisymm hle hge
                  have hbi : b.val * sfmBlockSize k ≤ i.val := Nat.div_mul_le_self i.val (sfmBlockSize k)
                  rw [hbeq, ← hl_eq] at hbi
                  exact Nat.not_lt_of_ge hbi hil
                simp [firstWhole, hspL_f]; exact hlt
            · right
              have hge : bR.val ≤ b.val := Nat.div_le_div_right (le_trans (Nat.sub_le r 1) hir)
              by_cases hspR' : spR = true
              · have hne : b ≠ bR := fun h => by dsimp only [spR] at hspR'; rw [← h, hsp_f] at hspR'; cases hspR'
                have : b.val ≠ bR.val := fun h => hne (Fin.ext h)
                simp [endWhole, hspR']; omega
              · have hspR_f : spR = false := Bool.eq_false_iff.mpr hspR'
                have hr_eq := hup_int.2.1 (fun h => by have := hspR_iff.mpr h; rw [hspR_f] at this; cases this)
                have hgt : bR.val < b.val := by
                  by_contra hle; push Not at hle
                  have hbeq : b.val = bR.val := Nat.le_antisymm hle hge
                  have hi_lt_end : i.val < min k ((b.val + 1) * sfmBlockSize k) := by
                    refine lt_min i.isLt ?_
                    have hmul : (b.val + 1) * sfmBlockSize k = i.val / sfmBlockSize k * sfmBlockSize k + sfmBlockSize k := by
                      dsimp only [b]; ring
                    rw [hmul]; exact Nat.lt_div_mul_add hBpos
                  rw [hbeq, ← hr_eq] at hi_lt_end
                  exact Nat.not_lt_of_ge hir hi_lt_end
                simp [endWhole, hspR_f]; exact hgt
          rcases hb_out with hbL' | hbR'
          · have := intervalLo_le (blockUpperCuts k cuts) (i.val / sfmBlockSize k)
            dsimp only [b] at hbL'; omega
          · -- `endWhole` is in `blockUpperCuts k cuts`, so `endWhole ≤ intervalLo (blockUpperCuts k cuts) b`!
            have hbw := hup_int.2.2 ⟨firstWhole, hmid.2⟩ (le_of_eq hfw_eq.symm) (by rw [← hew_eq]; exact hmid.1)
            have he_mem : endWhole = k' ∨ endWhole ∈ blockUpperCuts k cuts := by
              have hhi_m := intervalHi_mem k' (blockUpperCuts k cuts) firstWhole hmid.2
              rw [hew_eq, ← hbw.2.2]
              exact hhi_m
            rcases he_mem with hek | hmem
            · have := b.isLt; dsimp only [b] at hbR' this; omega
            · have := le_intervalLo_of_mem hmem hbR'
              dsimp only [b] at this; omega
        rw [Function.update_of_ne hne_up]
      · rfl

set_option maxHeartbeats 400000 in
/-- Combined invariant preservation and amortized cost bound for `blockedSplitMid`. -/
private theorem blockedSplitMid_spec (Lower : SFMFamily) {k : ℕ} {hk : 1 ≤ k}
    (st : BlockedState Lower k hk) (pos : Fin k)
    (hvc : ValidCuts k st.cuts) (hpos0 : 0 < pos.val) (hpos_not : pos.val ∉ st.cuts)
    (hblks : ∀ b : Fin (sfmNumBlocks k),
      (st.isSplitBlock b = true ↔ (blockLowerCuts k st.cuts b).Nonempty) ∧
      Lower.Valid (st.lower b) (blockLocalKeys st.keys b) (blockLowerCuts k st.cuts b) ∧
      (st.isSplitBlock b = false → st.blockMinEntry b = wholeBlockMin st.keys b))
    (hup : dyadicSFM.Valid st.upper (upperProxyKeys st.keys) (blockUpperCuts k st.cuts)) :
    let lo := intervalLo st.cuts pos.val
    let hi := intervalHi k st.cuts pos.val pos.isLt
    let cuts' := insert pos.val st.cuts
    let b : Fin (sfmNumBlocks k) := ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩
    let res := blockedSplitMid Lower st pos lo hi
    res.val.keys = st.keys ∧
    res.val.cuts = cuts' ∧
    (∀ b' : Fin (sfmNumBlocks k),
      (res.val.isSplitBlock b' = true ↔ (blockLowerCuts k cuts' b').Nonempty) ∧
      Lower.Valid (res.val.lower b') (blockLocalKeys st.keys b') (blockLowerCuts k cuts' b') ∧
      (res.val.isSplitBlock b' = false → res.val.blockMinEntry b' = wholeBlockMin st.keys b')) ∧
    dyadicSFM.Valid res.val.upper (upperProxyKeys st.keys) (blockUpperCuts k cuts') ∧
    res.val.ownerOfLower = st.ownerOfLower ∧
    res.val.ownerOfUpper = st.ownerOfUpper ∧
    res.val.ownerHi = st.ownerHi ∧
    res.val.ownerMin = st.ownerMin ∧
    (∀ b' : Fin (sfmNumBlocks k), b' ≠ b →
      res.val.isSplitBlock b' = st.isSplitBlock b' ∧
      blockLowerCuts k cuts' b' = blockLowerCuts k st.cuts b') ∧
    res.cost + dyadicSFM.remCost res.val.upper +
      ∑ b' : Fin (sfmNumBlocks k), Lower.remCost (res.val.lower b') ≤
      5 + dyadicSFM.remCost st.upper +
      ∑ b' : Fin (sfmNumBlocks k), Lower.remCost (st.lower b') := by
  dsimp only
  have hBpos := sfmBlockSize_pos k
  let b : Fin (sfmNumBlocks k) := ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩
  let off : Fin (sfmBlockLen k b) := toBlockOff pos
  let lo := intervalLo st.cuts pos.val
  let hi := intervalHi k st.cuts pos.val pos.isLt
  let cuts' := insert pos.val st.cuts
  have hdiv_pos : b.val * sfmBlockSize k + off.val = pos.val := toBlockOff_add pos
  have hcases := interval_insert_cases hpos0 pos.isLt hpos_not
  have hlo_lt : lo < pos.val := hcases.1
  have hhi_gt : pos.val < hi := hcases.2.1
  have hhi_le : hi ≤ k := intervalHi_le k st.cuts pos.val pos.isLt
  unfold blockedSplitMid
  by_cases hoff0 : off.val = 0
  · have hpos_eq_bB : pos.val = b.val * sfmBlockSize k := by omega
    have hb0 : 0 < b.val := by
      by_contra h0; have : b.val = 0 := by omega
      rw [this, zero_mul] at hpos_eq_bB; omega
    have hlow_same : ∀ b' : Fin (sfmNumBlocks k), blockLowerCuts k cuts' b' = blockLowerCuts k st.cuts b' := by
      intro b'; ext c
      simp only [blockLowerCuts, cuts', Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨g, ⟨rfl | hg, h1, h2⟩, rfl⟩
        · exfalso; have hlen := sfmBlockLen_le b'
          by_cases hlt : b'.val < b.val
          · have : (b'.val + 1) * sfmBlockSize k ≤ b.val * sfmBlockSize k := Nat.mul_le_mul_right _ hlt
            have : (b'.val + 1) * sfmBlockSize k = b'.val * sfmBlockSize k + sfmBlockSize k := by ring
            omega
          · have : b.val * sfmBlockSize k ≤ b'.val * sfmBlockSize k := Nat.mul_le_mul_right _ (by omega)
            omega
        · exact ⟨g, ⟨hg, h1, h2⟩, rfl⟩
      · rintro ⟨g, ⟨hg, h1, h2⟩, rfl⟩; exact ⟨g, ⟨Or.inr hg, h1, h2⟩, rfl⟩
    have hup_eq : blockUpperCuts k cuts' = insert b.val (blockUpperCuts k st.cuts) := by
      ext c
      simp only [blockUpperCuts, cuts', Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico, hlow_same]
      constructor
      · rintro ⟨⟨hc1, hc2⟩, ((hcb | hcb') | hrest)⟩
        · left; exact Nat.eq_of_mul_eq_mul_right hBpos (hcb.trans hpos_eq_bB)
        · right; exact ⟨⟨hc1, hc2⟩, Or.inl hcb'⟩
        · right; exact ⟨⟨hc1, hc2⟩, Or.inr hrest⟩
      · rintro (rfl | ⟨⟨hc1, hc2⟩, hrest⟩)
        · exact ⟨⟨hb0, b.isLt⟩, Or.inl (Or.inl hpos_eq_bB.symm)⟩
        · refine ⟨⟨hc1, hc2⟩, ?_⟩
          rcases hrest with h1 | h2 | h3
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
    have hb_mem_iff : b.val ∈ blockUpperCuts k st.cuts ↔
        st.isSplitBlock ⟨b.val - 1, by omega⟩ = true ∨ st.isSplitBlock b = true := by
      dsimp only [blockUpperCuts]
      rw [Finset.mem_filter, Finset.mem_Ico, and_iff_right ⟨hb0, b.isLt⟩]
      have hnot_bB : b.val * sfmBlockSize k ∉ st.cuts := by rw [← hpos_eq_bB]; exact hpos_not
      simp only [hnot_bB, false_or]
      have h1 := (hblks ⟨b.val - 1, by omega⟩).1
      have h2 := (hblks b).1
      constructor
      · rintro (⟨_, hne1⟩ | ⟨_, hne2⟩)
        · exact Or.inl (h1.mpr hne1)
        · exact Or.inr (h2.mpr hne2)
      · rintro (hs1 | hs2)
        · exact Or.inl ⟨by omega, h1.mp hs1⟩
        · exact Or.inr ⟨b.isLt, h2.mp hs2⟩
    have hoff0' : (toBlockOff pos).val = 0 := hoff0
    have hb0' : 0 < (⟨pos.val / sfmBlockSize k, div_block_lt pos⟩ : Fin (sfmNumBlocks k)).val := hb0
    rw [dite_eq_left_of_eq_true (eq_true hoff0'), dite_eq_left_of_eq_true (eq_true hb0'),
      sfm_bind_emit_cost, sfm_bind_emit_val, sfm_bind_emit_cost, sfm_bind_emit_val]
    by_cases hboth : (!st.isSplitBlock ⟨b.val - 1, by omega⟩ && !st.isSplitBlock b) = true
    · have hboth' : (!st.isSplitBlock ⟨pos.val / sfmBlockSize k - 1, by have := div_block_lt pos; omega⟩ &&
          !st.isSplitBlock ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩) = true := hboth
      simp only [hboth', ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost]
      have hb_not : b.val ∉ blockUpperCuts k st.cuts := by
        intro hmem
        rcases hb_mem_iff.mp hmem with h1 | h2
        · simp [h1] at hboth
        · simp [h2] at hboth
      have hsv := dyadicSFM.split_valid st.upper (upperProxyKeys st.keys) (blockUpperCuts k st.cuts) b
        (blockUpperCuts_valid k st.cuts) hup hb0 hb_not
      have hsc := dyadicSFM.split_cost st.upper (upperProxyKeys st.keys) (blockUpperCuts k st.cuts) b
        (blockUpperCuts_valid k st.cuts) hup hb0 hb_not
      refine ⟨trivial, trivial, fun b' => by rw [hlow_same b']; exact hblks b', by rwa [hup_eq],
        trivial, trivial, trivial, trivial, fun b' _ => ⟨trivial, hlow_same b'⟩, by dsimp only [b] at hsc; omega⟩
    · have hboth_f : (!st.isSplitBlock ⟨pos.val / sfmBlockSize k - 1, by have := div_block_lt pos; omega⟩ &&
          !st.isSplitBlock ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩) = false :=
        Bool.eq_false_iff.mpr hboth
      simp only [hboth_f, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      have hb_in : b.val ∈ blockUpperCuts k st.cuts := by
        apply hb_mem_iff.mpr
        cases h1 : st.isSplitBlock ⟨b.val - 1, by omega⟩ <;> cases h2 : st.isSplitBlock b
        · exfalso; apply hboth; simp [h1, h2]
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      have hup_same : blockUpperCuts k cuts' = blockUpperCuts k st.cuts := by
        rw [hup_eq, Finset.insert_eq_of_mem hb_in]
      refine ⟨trivial, trivial, fun b' => by rw [hlow_same b']; exact hblks b', by rwa [hup_same],
        trivial, trivial, trivial, trivial, fun b' _ => ⟨trivial, hlow_same b'⟩, by omega⟩
  · -- Internal cut inside block `b`: `0 < off.val < sfmBlockLen k b`
    have hoff_pos : 0 < off.val := by omega
    have hoff_not : off.val ∉ blockLowerCuts k st.cuts b := by
      intro hmem
      obtain ⟨g, hg, hsub⟩ := Finset.mem_image.mp hmem
      have ⟨hg_in, hg1, _⟩ := Finset.mem_filter.mp hg
      have hgeq : g = pos.val := by omega
      exact hpos_not (hgeq ▸ hg_in)
    have hlow_b : blockLowerCuts k cuts' b = insert off.val (blockLowerCuts k st.cuts b) := by
      ext c
      simp only [blockLowerCuts, cuts', Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨g, ⟨rfl | hg, h1, h2⟩, rfl⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨g, ⟨hg, h1, h2⟩, rfl⟩
      · rintro (rfl | ⟨g, ⟨hg, h1, h2⟩, rfl⟩)
        · exact ⟨pos.val, ⟨Or.inl rfl, by omega, by have := off.isLt; omega⟩, by omega⟩
        · exact ⟨g, ⟨Or.inr hg, h1, h2⟩, rfl⟩
    have hlow_other : ∀ b' : Fin (sfmNumBlocks k), b' ≠ b → blockLowerCuts k cuts' b' = blockLowerCuts k st.cuts b' := by
      intro b' hne; ext c
      simp only [blockLowerCuts, cuts', Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨g, ⟨rfl | hg, h1, h2⟩, rfl⟩
        · exfalso
          have hne_val : b'.val ≠ b.val := fun h => hne (Fin.ext h)
          have hlen' := sfmBlockLen_le b'
          have hlen := sfmBlockLen_le b
          have hoff_lt := off.isLt
          by_cases hlt : b'.val < b.val
          · have : (b'.val + 1) * sfmBlockSize k ≤ b.val * sfmBlockSize k := Nat.mul_le_mul_right _ hlt
            have : (b'.val + 1) * sfmBlockSize k = b'.val * sfmBlockSize k + sfmBlockSize k := by ring
            omega
          · have : (b.val + 1) * sfmBlockSize k ≤ b'.val * sfmBlockSize k := Nat.mul_le_mul_right _ (by omega)
            have : (b.val + 1) * sfmBlockSize k = b.val * sfmBlockSize k + sfmBlockSize k := by ring
            omega
        · exact ⟨g, ⟨hg, h1, h2⟩, rfl⟩
      · rintro ⟨g, ⟨hg, h1, h2⟩, rfl⟩; exact ⟨g, ⟨Or.inr hg, h1, h2⟩, rfl⟩
    have hlow_sv : Lower.Valid (Lower.split (st.lower b) off).val (blockLocalKeys st.keys b) (blockLowerCuts k cuts' b) := by
      rw [hlow_b]
      exact Lower.split_valid (st.lower b) (blockLocalKeys st.keys b) (blockLowerCuts k st.cuts b) off
        (blockLowerCuts_valid st.cuts b) (hblks b).2.1 hoff_pos hoff_not
    have hlow_sc := Lower.split_cost (st.lower b) (blockLocalKeys st.keys b) (blockLowerCuts k st.cuts b) off
      (blockLowerCuts_valid st.cuts b) (hblks b).2.1 hoff_pos hoff_not
    have hsum_low :
        (Lower.split (st.lower b) off).cost +
          ∑ b' : Fin (sfmNumBlocks k), Lower.remCost (if h : b' = b then h ▸ (Lower.split (st.lower b) off).val else st.lower b') ≤
          ∑ b' : Fin (sfmNumBlocks k), Lower.remCost (st.lower b') := by
      have hrew : ∀ (f : Fin (sfmNumBlocks k) → ℕ), ∑ b' : Fin (sfmNumBlocks k), f b' = f b + ∑ b' ∈ Finset.univ.erase b, f b' := by
        intro f; rw [Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      rw [hrew, hrew (fun b' => Lower.remCost (st.lower b'))]
      simp only [↓reduceDIte]
      have heq_rest : ∑ b' ∈ Finset.univ.erase b,
          Lower.remCost (if h : b' = b then h ▸ (Lower.split (st.lower b) off).val else st.lower b') =
          ∑ b' ∈ Finset.univ.erase b, Lower.remCost (st.lower b') := by
        refine Finset.sum_congr rfl fun b' hb' => ?_
        have hne := (Finset.mem_erase.mp hb').1
        simp [hne]
      rw [heq_rest]; omega
    have hnot_pos : ∀ m, m * sfmBlockSize k ≠ pos.val := by
      intro m hm
      have h1 : (m * sfmBlockSize k) % sfmBlockSize k = 0 := Nat.mul_mod_left m (sfmBlockSize k)
      have h2 : pos.val % sfmBlockSize k = off.val := by
        have := sfmBlockLen_le b; have := off.isLt
        rw [← hdiv_pos, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hm, h2] at h1; omega
    have hoff0' : (toBlockOff pos).val ≠ 0 := hoff0
    rw [dite_eq_right_of_eq_false (eq_false hoff0'), Comp.bind_cost', Comp.bind_val',
      sfm_bind_emit_cost, sfm_bind_emit_val]
    by_cases hwas : st.isSplitBlock b = true
    · have hwas' : st.isSplitBlock ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩ = true := hwas
      simp only [hwas', ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      have hne_old : (blockLowerCuts k st.cuts b).Nonempty := (hblks b).1.mp hwas
      have hup_same : blockUpperCuts k cuts' = blockUpperCuts k st.cuts := by
        ext c
        simp only [blockUpperCuts, cuts', Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
        constructor
        · rintro ⟨hc_ico, hcond⟩
          refine ⟨hc_ico, ?_⟩
          rcases hcond with (hcb | hcb) | ⟨h1, hne1⟩ | ⟨h2, hne2⟩
          · exact absurd hcb (hnot_pos c)
          · exact Or.inl hcb
          · right; left; refine ⟨h1, ?_⟩
            by_cases heq : (⟨c - 1, h1⟩ : Fin (sfmNumBlocks k)) = b
            · rw [heq]; exact hne_old
            · rwa [← hlow_other _ heq]
          · right; right; refine ⟨h2, ?_⟩
            by_cases heq : (⟨c, h2⟩ : Fin (sfmNumBlocks k)) = b
            · rw [heq]; exact hne_old
            · rwa [← hlow_other _ heq]
        · rintro ⟨hc_ico, hcond⟩
          refine ⟨hc_ico, ?_⟩
          rcases hcond with hcb | ⟨h1, hne1⟩ | ⟨h2, hne2⟩
          · exact Or.inl (Or.inr hcb)
          · right; left; refine ⟨h1, ?_⟩
            by_cases heq : (⟨c - 1, h1⟩ : Fin (sfmNumBlocks k)) = b
            · rw [heq, hlow_b]; exact ⟨off.val, Finset.mem_insert_self _ _⟩
            · rwa [hlow_other _ heq]
          · right; right; refine ⟨h2, ?_⟩
            by_cases heq : (⟨c, h2⟩ : Fin (sfmNumBlocks k)) = b
            · rw [heq, hlow_b]; exact ⟨off.val, Finset.mem_insert_self _ _⟩
            · rwa [hlow_other _ heq]
      refine ⟨trivial, trivial, fun b' => ?_, by rwa [hup_same], trivial, trivial, trivial, trivial,
        fun b' hne => ⟨trivial, hlow_other b' hne⟩, by dsimp only [b, off] at hsum_low; omega⟩
      by_cases hbe : b' = b
      · have hb_eq : b' = ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩ := hbe
        subst hb_eq
        dsimp only [b, off, cuts'] at hwas hlow_b hlow_sv
        refine ⟨by simp [hwas, hlow_b], by simp only [↓reduceDIte]; exact hlow_sv, fun h => by rw [hwas] at h; cases h⟩
      · have hne' : b' ≠ ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩ := hbe
        rw [dite_eq_right_of_eq_false (eq_false hne'), hlow_other b' hbe]
        exact hblks b'
    · -- Block `b` was whole (`st.isSplitBlock b = false`)!
      have hwas_f : st.isSplitBlock b = false := Bool.eq_false_iff.mpr hwas
      have hwas_f' : st.isSplitBlock ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩ = false := hwas_f
      simp only [hwas_f', Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost]
      have hwhole_b : ¬ (blockLowerCuts k st.cuts b).Nonempty := fun h => by
        have := (hblks b).1.mpr h; rw [hwas_f] at this; cases this
      have hlo_le_bB : lo ≤ b.val * sfmBlockSize k := by
        rcases intervalLo_mem st.cuts pos.val with h0 | hmem
        · change intervalLo st.cuts pos.val ≤ _; omega
        · by_contra hgt; push Not at hgt
          exact hwhole_b ⟨lo - b.val * sfmBlockSize k, Finset.mem_image.mpr ⟨lo, Finset.mem_filter.mpr ⟨hmem, hgt, by have := off.isLt; omega⟩, rfl⟩⟩
      have hbEnd_le_hi : b.val * sfmBlockSize k + sfmBlockLen k b ≤ hi := by
        rcases intervalHi_mem k st.cuts pos.val pos.isLt with hk' | hmem
        · have := block_end_le_k b; change _ ≤ intervalHi k st.cuts pos.val pos.isLt; omega
        · by_contra hlt; push Not at hlt
          exact hwhole_b ⟨hi - b.val * sfmBlockSize k, Finset.mem_image.mpr ⟨hi, Finset.mem_filter.mpr ⟨hmem, by omega, hlt⟩, rfl⟩⟩
      let uCuts0 := blockUpperCuts k st.cuts
      let uCuts1 := if 0 < b.val then insert b.val uCuts0 else uCuts0
      let uCuts2 := if b.val + 1 < sfmNumBlocks k then insert (b.val + 1) uCuts1 else uCuts1
      have huCuts2_eq : blockUpperCuts k cuts' = uCuts2 := by
        ext c
        by_cases hc_eq_b1 : c = b.val + 1
        · subst hc_eq_b1
          by_cases hlt1 : b.val + 1 < sfmNumBlocks k
          · have hRHS : b.val + 1 ∈ uCuts2 := by dsimp only [uCuts2]; simp [hlt1]
            have hLHS : b.val + 1 ∈ blockUpperCuts k cuts' := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt1⟩, Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
              have heq : (⟨b.val + 1 - 1, by omega⟩ : Fin (sfmNumBlocks k)) = b := Fin.ext rfl
              rw [heq, hlow_b]; exact ⟨off.val, Finset.mem_insert_self _ _⟩
            exact iff_of_true hLHS hRHS
          · have hLHS : b.val + 1 ∉ blockUpperCuts k cuts' := by
              intro hm; have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2; omega
            have hRHS : b.val + 1 ∉ uCuts2 := by
              intro hm; dsimp only [uCuts2, uCuts1, uCuts0] at hm
              simp only [hlt1, ↓reduceIte] at hm
              split_ifs at hm
              · rcases Finset.mem_insert.mp hm with h1 | h2
                · omega
                · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).2; omega
              · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2; omega
            exact iff_of_false hLHS hRHS
        · by_cases hc_eq_b : c = b.val
          · subst hc_eq_b
            by_cases hb0 : 0 < b.val
            · have hLHS : b.val ∈ blockUpperCuts k cuts' := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb0, b.isLt⟩, Or.inr (Or.inr ⟨b.isLt, ?_⟩)⟩
                rw [hlow_b]; exact ⟨off.val, Finset.mem_insert_self _ _⟩
              have hRHS : b.val ∈ uCuts2 := by
                dsimp only [uCuts2, uCuts1]; simp only [hb0, ↓reduceIte]; split_ifs <;> simp
              exact iff_of_true hLHS hRHS
            · have hLHS : b.val ∉ blockUpperCuts k cuts' := by
                intro hm; have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1; omega
              have hRHS : b.val ∉ uCuts2 := by
                intro hm; dsimp only [uCuts2, uCuts1, uCuts0] at hm
                simp only [hb0, ↓reduceIte] at hm
                split_ifs at hm
                · rcases Finset.mem_insert.mp hm with h1 | h2
                  · omega
                  · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
                · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1; omega
              exact iff_of_false hLHS hRHS
          · have hRHS_iff : c ∈ uCuts2 ↔ c ∈ blockUpperCuts k st.cuts := by
              dsimp only [uCuts2, uCuts1, uCuts0]; split_ifs <;> simp [hc_eq_b1, hc_eq_b]
            rw [hRHS_iff]
            simp only [blockUpperCuts, cuts', Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
            constructor
            · rintro ⟨hc_ico, hcond⟩
              refine ⟨hc_ico, ?_⟩
              rcases hcond with (hpos_eq | hcb) | ⟨h1, hne1⟩ | ⟨h2, hne2⟩
              · exact absurd hpos_eq (hnot_pos c)
              · exact Or.inl hcb
              · right; left; refine ⟨h1, ?_⟩
                have hne' : (⟨c - 1, h1⟩ : Fin (sfmNumBlocks k)) ≠ b := fun h => hc_eq_b1 (by have := congrArg Fin.val h; dsimp at this; omega)
                rwa [← hlow_other _ hne']
              · right; right; refine ⟨h2, ?_⟩
                have hne' : (⟨c, h2⟩ : Fin (sfmNumBlocks k)) ≠ b := fun h => hc_eq_b (congrArg Fin.val h)
                rwa [← hlow_other _ hne']
            · rintro ⟨hc_ico, hcond⟩
              refine ⟨hc_ico, ?_⟩
              rcases hcond with hcb | ⟨h1, hne1⟩ | ⟨h2, hne2⟩
              · exact Or.inl (Or.inr hcb)
              · right; left; refine ⟨h1, ?_⟩
                have hne' : (⟨c - 1, h1⟩ : Fin (sfmNumBlocks k)) ≠ b := fun h => hc_eq_b1 (by have := congrArg Fin.val h; dsimp at this; omega)
                rwa [hlow_other _ hne']
              · right; right; refine ⟨h2, ?_⟩
                have hne' : (⟨c, h2⟩ : Fin (sfmNumBlocks k)) ≠ b := fun h => hc_eq_b (congrArg Fin.val h)
                rwa [hlow_other _ hne']
      let up1Comp := if hL : 0 < b.val ∧ lo < b.val * sfmBlockSize k then
          let bPrev : Fin (sfmNumBlocks k) := ⟨b.val - 1, by omega⟩
          Comp.bind (Comp.emit Op.arrayRead (st.isSplitBlock bPrev)) fun spPrev =>
          if (!spPrev) = true then dyadicSFM.split st.upper b else Comp.pure st.upper
        else Comp.pure st.upper
      have hup1_both : dyadicSFM.Valid up1Comp.val (upperProxyKeys st.keys) uCuts1 ∧
          up1Comp.cost + dyadicSFM.remCost up1Comp.val ≤ 2 + dyadicSFM.remCost st.upper := by
        by_cases hb0 : 0 < b.val
        · have hu1 : uCuts1 = insert b.val uCuts0 := by dsimp only [uCuts1]; simp [hb0]
          rw [hu1]; dsimp only [up1Comp]
          by_cases hlo_lt_bB : lo < b.val * sfmBlockSize k
          · have hL : 0 < b.val ∧ lo < b.val * sfmBlockSize k := ⟨hb0, hlo_lt_bB⟩
            rw [dite_eq_left_of_eq_true (eq_true hL), sfm_bind_emit_cost, sfm_bind_emit_val]
            have hbB_not : b.val * sfmBlockSize k ∉ st.cuts := fun hmem =>
              no_cut_inside k st.cuts pos.val pos.isLt (b.val * sfmBlockSize k) hmem ⟨hlo_lt_bB, by omega⟩
            by_cases hspPrev : st.isSplitBlock ⟨b.val - 1, by omega⟩ = true
            · simp only [hspPrev, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
              have hb_in : b.val ∈ uCuts0 := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb0, b.isLt⟩,
                Or.inr (Or.inl ⟨by omega, (hblks ⟨b.val - 1, by omega⟩).1.mp hspPrev⟩)⟩
              exact ⟨by rwa [Finset.insert_eq_of_mem hb_in], by omega⟩
            · have hspPrev_f : st.isSplitBlock ⟨b.val - 1, by omega⟩ = false := Bool.eq_false_iff.mpr hspPrev
              simp only [hspPrev_f, Bool.not_false, ↓reduceIte]
              have hb_not : b.val ∉ uCuts0 := by
                intro hmem
                rcases (Finset.mem_filter.mp hmem).2 with h1 | ⟨_, hne1⟩ | ⟨_, hne2⟩
                · exact hbB_not h1
                · have := (hblks ⟨b.val - 1, by omega⟩).1.mpr hne1; rw [hspPrev_f] at this; cases this
                · exact hwhole_b hne2
              have hsv := dyadicSFM.split_valid st.upper (upperProxyKeys st.keys) uCuts0 b
                (blockUpperCuts_valid k st.cuts) hup hb0 hb_not
              have hsc := dyadicSFM.split_cost st.upper (upperProxyKeys st.keys) uCuts0 b
                (blockUpperCuts_valid k st.cuts) hup hb0 hb_not
              exact ⟨hsv, by omega⟩
          · have hL : ¬ (0 < b.val ∧ lo < b.val * sfmBlockSize k) := by omega
            rw [dite_eq_right_of_eq_false (eq_false hL)]
            simp only [Comp.pure_val, Comp.pure_cost]
            have hlo_eq_bB : lo = b.val * sfmBlockSize k := by omega
            have hbB_in : b.val * sfmBlockSize k ∈ st.cuts := by
              rcases intervalLo_mem st.cuts pos.val with h0 | hmem
              · have : 0 < b.val * sfmBlockSize k := Nat.mul_pos hb0 hBpos; change intervalLo st.cuts pos.val = 0 at h0; omega
              · rwa [← hlo_eq_bB]
            have hb_in : b.val ∈ uCuts0 := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb0, b.isLt⟩, Or.inl hbB_in⟩
            exact ⟨by rwa [Finset.insert_eq_of_mem hb_in], by omega⟩
        · have hu1 : uCuts1 = uCuts0 := by dsimp only [uCuts1]; simp [hb0]
          rw [hu1]; dsimp only [up1Comp]
          have hL : ¬ (0 < b.val ∧ lo < b.val * sfmBlockSize k) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hL)]
          simp only [Comp.pure_val, Comp.pure_cost]
          exact ⟨hup, by omega⟩
      have huCuts1_valid : ValidCuts (sfmNumBlocks k) uCuts1 := by
        dsimp only [uCuts1]; split_ifs with hb0
        · exact validCuts_insert (blockUpperCuts_valid k st.cuts) hb0 b.isLt
        · exact blockUpperCuts_valid k st.cuts
      let up2Comp := if hR : b.val + 1 < sfmNumBlocks k ∧ (b.val + 1) * sfmBlockSize k < hi then
          let bNext : Fin (sfmNumBlocks k) := ⟨b.val + 1, hR.1⟩
          Comp.bind (Comp.emit Op.arrayRead (st.isSplitBlock bNext)) fun spNext =>
          if (!spNext) = true then dyadicSFM.split up1Comp.val bNext else Comp.pure up1Comp.val
        else Comp.pure up1Comp.val
      have hup2_both : dyadicSFM.Valid up2Comp.val (upperProxyKeys st.keys) uCuts2 ∧
          up2Comp.cost + dyadicSFM.remCost up2Comp.val ≤ 2 + dyadicSFM.remCost up1Comp.val := by
        by_cases hb1 : b.val + 1 < sfmNumBlocks k
        · have hu2 : uCuts2 = insert (b.val + 1) uCuts1 := by dsimp only [uCuts2]; simp [hb1]
          rw [hu2]; dsimp only [up2Comp]
          have hb1_lt_k : (b.val + 1) * sfmBlockSize k < k := blockStart_lt ⟨b.val + 1, hb1⟩
          have hb1_le_hi : (b.val + 1) * sfmBlockSize k ≤ hi := by
            unfold sfmBlockLen at hbEnd_le_hi
            rw [min_eq_right (le_of_lt hb1_lt_k)] at hbEnd_le_hi
            have : (b.val + 1) * sfmBlockSize k = b.val * sfmBlockSize k + sfmBlockSize k := by ring
            omega
          by_cases hhi_gt_b1 : (b.val + 1) * sfmBlockSize k < hi
          · have hR : b.val + 1 < sfmNumBlocks k ∧ (b.val + 1) * sfmBlockSize k < hi := ⟨hb1, hhi_gt_b1⟩
            rw [dite_eq_left_of_eq_true (eq_true hR), sfm_bind_emit_cost, sfm_bind_emit_val]
            have hb1B_not : (b.val + 1) * sfmBlockSize k ∉ st.cuts := fun hmem =>
              no_cut_inside k st.cuts pos.val pos.isLt ((b.val + 1) * sfmBlockSize k) hmem
                ⟨by
                  have := sfmBlockLen_le b
                  have := off.isLt
                  have hmul : (b.val + 1) * sfmBlockSize k = b.val * sfmBlockSize k + sfmBlockSize k := by ring
                  change lo < _
                  omega, hhi_gt_b1⟩
            by_cases hspNext : st.isSplitBlock ⟨b.val + 1, hb1⟩ = true
            · simp only [hspNext, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
              have hb1_in0 : b.val + 1 ∈ uCuts0 := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hb1⟩,
                Or.inr (Or.inr ⟨hb1, (hblks ⟨b.val + 1, hb1⟩).1.mp hspNext⟩)⟩
              have hb1_in1 : b.val + 1 ∈ uCuts1 := by dsimp only [uCuts1]; split_ifs <;> simp [hb1_in0]
              exact ⟨by rw [Finset.insert_eq_of_mem hb1_in1]; exact hup1_both.1, by omega⟩
            · have hspNext_f : st.isSplitBlock ⟨b.val + 1, hb1⟩ = false := Bool.eq_false_iff.mpr hspNext
              simp only [hspNext_f, Bool.not_false, ↓reduceIte]
              have hb1_not1 : b.val + 1 ∉ uCuts1 := by
                intro hmem
                have hmem0 : b.val + 1 ∈ uCuts0 := by
                  dsimp only [uCuts1] at hmem; split_ifs at hmem
                  · exact (Finset.mem_insert.mp hmem).resolve_left (by omega)
                  · exact hmem
                rcases (Finset.mem_filter.mp hmem0).2 with h1 | ⟨hlt1, hne1⟩ | ⟨_, hne2⟩
                · exact hb1B_not h1
                · have heq : (⟨b.val + 1 - 1, hlt1⟩ : Fin (sfmNumBlocks k)) = b := Fin.ext rfl
                  rw [heq] at hne1; exact hwhole_b hne1
                · have := (hblks ⟨b.val + 1, hb1⟩).1.mpr hne2; rw [hspNext_f] at this; cases this
              have hsv := dyadicSFM.split_valid up1Comp.val (upperProxyKeys st.keys) uCuts1 ⟨b.val + 1, hb1⟩
                huCuts1_valid hup1_both.1 (by dsimp; omega) hb1_not1
              have hsc := dyadicSFM.split_cost up1Comp.val (upperProxyKeys st.keys) uCuts1 ⟨b.val + 1, hb1⟩
                huCuts1_valid hup1_both.1 (by dsimp; omega) hb1_not1
              exact ⟨hsv, by omega⟩
          · have hR : ¬ (b.val + 1 < sfmNumBlocks k ∧ (b.val + 1) * sfmBlockSize k < hi) := by omega
            rw [dite_eq_right_of_eq_false (eq_false hR)]
            simp only [Comp.pure_val, Comp.pure_cost]
            have hhi_eq_b1 : hi = (b.val + 1) * sfmBlockSize k := by omega
            have hb1B_in : (b.val + 1) * sfmBlockSize k ∈ st.cuts := by
              rcases intervalHi_mem k st.cuts pos.val pos.isLt with hk' | hmem
              · change intervalHi k st.cuts pos.val pos.isLt = k at hk'; omega
              · rwa [← hhi_eq_b1]
            have hb1_in0 : b.val + 1 ∈ uCuts0 := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hb1⟩, Or.inl hb1B_in⟩
            have hb1_in1 : b.val + 1 ∈ uCuts1 := by dsimp only [uCuts1]; split_ifs <;> simp [hb1_in0]
            exact ⟨by rw [Finset.insert_eq_of_mem hb1_in1]; exact hup1_both.1, by omega⟩
        · have hu2 : uCuts2 = uCuts1 := by dsimp only [uCuts2]; simp [hb1]
          rw [hu2]; dsimp only [up2Comp]
          have hR : ¬ (b.val + 1 < sfmNumBlocks k ∧ (b.val + 1) * sfmBlockSize k < hi) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hR)]
          simp only [Comp.pure_val, Comp.pure_cost]
          exact ⟨hup1_both.1, by omega⟩
      refine ⟨trivial, trivial, fun b' => ?_, by rw [huCuts2_eq]; exact hup2_both.1, trivial, trivial, trivial, trivial,
        fun b' hne => ⟨by have hne' : b' ≠ ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩ := hne; simp [Function.update_of_ne hne'], hlow_other b' hne⟩, ?_⟩
      · by_cases hbe : b' = b
        · have hb_eq : b' = ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩ := hbe
          subst hb_eq
          dsimp only [b, off, cuts'] at hlow_b hlow_sv
          refine ⟨by simp [hlow_b], by simp only [↓reduceDIte]; exact hlow_sv, fun h => by simp at h⟩
        · have hne' : b' ≠ ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩ := hbe
          rw [Function.update_of_ne hne', dite_eq_right_of_eq_false (eq_false hne'), hlow_other b' hbe]
          exact hblks b'
      · have h1 := hup1_both.2; have h2 := hup2_both.2
        dsimp only [up1Comp, up2Comp, b, off, lo, hi] at h1 h2 hsum_low
        omega

set_option maxHeartbeats 600000 in
/-- **Generic One-Level Blocking Functor (Lemma 3.11)**: given any `Lower : SFMFamily`,
`blockedSFM Lower` wraps `Lower` inside blocks of size `B = max 2 ⌈log₂(k + 1)⌉`
with a dyadic upper structure on `⌈k / B⌉` proxies. -/
noncomputable def blockedSFM (Lower : SFMFamily) : SFMFamily where
  State := BlockedState Lower
  Valid := BlockedValid Lower
  remCost := blockedRemCost Lower
  budgetPerElem := fun k =>
    (400 + Lower.findCost + blockedSplitOverhead Lower) + Lower.budgetPerElem (sfmBlockSize k)
  budgetPerElem_mono := by
    intro a b hab
    dsimp only
    have := Lower.budgetPerElem_mono (sfmBlockSize_mono hab)
    omega
  decCost := 25 + Lower.decCost + dyadicSFM.decCost + Lower.descCost + dyadicSFM.descCost
  findCost := 4 + max Lower.descCost dyadicSFM.descCost
  descCost := 3 + max Lower.descCost dyadicSFM.descCost
  init := fun {k hk} keys => blockedInit Lower hk keys
  split := fun st pos => blockedSplit Lower st pos
  decrease := fun st i val => blockedDecrease Lower st i val
  findMin := fun st i => blockedFindMin Lower st i
  descId := fun st i => blockedLookupOwner Lower st i
  init_valid := by
    intro k hk keys
    unfold blockedInit BlockedValid
    simp only [Comp.bind_val', Comp.emitN_val, Comp.emit_val, buildLowerBlockMinima_val]
    set k' := sfmNumBlocks k
    have hk' := sfmNumBlocks_pos hk
    have hlowAux := (initLowerBlocksAux_spec Lower keys k' (le_refl _)).1
    have hlow_valid : ∀ b : Fin k',
        Lower.Valid ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt)
          (blockLocalKeys keys b) (blockLowerCuts k ∅ b) := by
      intro b; rw [hlowAux b b.isLt, blockLowerCuts_empty]
      exact Lower.init_valid (blockLocalKeys keys b)
    have hbm_eq : ∀ b : Fin k',
        shiftKeyEntry b (Lower.findMin ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt) ⟨0, sfmBlockLen_pos b⟩).val =
        wholeBlockMin keys b := by
      intro b
      have hf := (Lower.findMin_spec _ (blockLocalKeys keys b) ∅ ⟨0, sfmBlockLen_pos b⟩
        (validCuts_empty _) (by rw [← blockLowerCuts_empty b]; exact hlow_valid b)).1
      rw [hf]; unfold specFindMin wholeBlockMin
      simp only [intervalLo_empty, intervalHi_empty]
      rw [rangeMin_block_shift]
      simp
    have hproxy_eq : (fun b : Fin k' => (shiftKeyEntry b
        (Lower.findMin ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt) ⟨0, sfmBlockLen_pos b⟩).val).key) =
        upperProxyKeys keys := by
      funext b; unfold upperProxyKeys; rw [hbm_eq b]
    have hup_valid : dyadicSFM.Valid
        (dyadicSFM.init (k := k') (hk := hk') (fun b : Fin k' =>
          (shiftKeyEntry b (Lower.findMin ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt) ⟨0, sfmBlockLen_pos b⟩).val).key)).val
        (upperProxyKeys keys) (blockUpperCuts k ∅) := by
      rw [hproxy_eq, blockUpperCuts_empty]
      exact dyadicSFM.init_valid (upperProxyKeys keys)
    have hud0 := (dyadicSFM.descId_spec _ (upperProxyKeys keys) ∅ ⟨0, hk'⟩
      (validCuts_empty _) (by rw [← blockUpperCuts_empty k]; exact hup_valid)).1
    have huf0 := (dyadicSFM.findMin_spec _ (upperProxyKeys keys) ∅ ⟨0, hk'⟩
      (validCuts_empty _) (by rw [← blockUpperCuts_empty k]; exact hup_valid)).1
    refine ⟨trivial, trivial, ?_, hup_valid, ?_⟩
    · intro b
      refine ⟨by simp [blockLowerCuts_empty], hlow_valid b, fun _ => hbm_eq b⟩
    · intro i
      simp only [Bool.false_eq_true, ↓reduceIte, blockUpperCuts_empty, intervalLo_empty,
        intervalHi_empty, Function.update_self]
      refine ⟨by rw [hud0, intervalLo_empty, Function.update_self], trivial, ?_⟩
      rw [hbm_eq, huf0]; unfold specFindMin
      simp only [intervalLo_empty, intervalHi_empty]
      have hpr := upperProxy_rangeMin keys (b1 := 0) (b2 := k') hk' (le_refl _)
      have hmin_k : min k (k' * sfmBlockSize k) = k := by
        apply min_eq_left
        have hB := sfmBlockSize_pos k
        have hlt : k + sfmBlockSize k - 1 < (k' + 1) * sfmBlockSize k := by
          dsimp [k', sfmNumBlocks]
          exact (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
        have : (k' + 1) * sfmBlockSize k = k' * sfmBlockSize k + sfmBlockSize k := by ring
        omega
      rw [hpr]
      congr 1
      · simp
  init_cost := by
    intro k hk keys
    unfold blockedInit blockedRemCost
    simp only [Comp.bind_cost', Comp.emitN_cost, Comp.emit_cost, Comp.bind_val',
      Comp.emitN_val, Comp.emit_val, buildLowerBlockMinima_val, Finset.card_empty, Nat.sub_zero]
    set k' := sfmNumBlocks k
    have hk' := sfmNumBlocks_pos hk
    have hk'_le : k' ≤ k := sfmNumBlocks_le hk
    have hlowSpec := initLowerBlocksAux_spec Lower keys k' (le_refl _)
    have hblockQueries:=initializedLowerBlockMinima_cost Lower hk keys
    have hlow_sum_cost : (initLowerBlocksAux Lower keys k' (le_refl _)).cost +
        ∑ b : Fin k', Lower.remCost ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt) ≤
        k * Lower.budgetPerElem (sfmBlockSize k) := by
      rw [hlowSpec.2]
      have hfilt : Finset.univ.filter (fun b : Fin k' => b.val < k') = Finset.univ := by
        ext b; simp
      rw [hfilt, ← Finset.sum_add_distrib]
      calc ∑ b : Fin k', ((Lower.init (hk := sfmBlockLen_pos b) (blockLocalKeys keys b)).cost +
              Lower.remCost ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt))
          = ∑ b : Fin k', ((Lower.init (hk := sfmBlockLen_pos b) (blockLocalKeys keys b)).cost +
              Lower.remCost (Lower.init (hk := sfmBlockLen_pos b) (blockLocalKeys keys b)).val) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hlowSpec.1 b b.isLt]
        _ ≤ ∑ b : Fin k', sfmBlockLen k b * Lower.budgetPerElem (sfmBlockLen k b) := by
            apply Finset.sum_le_sum; intro b _
            exact Lower.init_cost (hk := sfmBlockLen_pos b) (blockLocalKeys keys b)
        _ ≤ ∑ b : Fin k', sfmBlockLen k b * Lower.budgetPerElem (sfmBlockSize k) := by
            apply Finset.sum_le_sum; intro b _
            exact Nat.mul_le_mul_left _ (Lower.budgetPerElem_mono (sfmBlockLen_le b))
        _ = (∑ b : Fin k', sfmBlockLen k b) * Lower.budgetPerElem (sfmBlockSize k) :=
            (Finset.sum_mul ..).symm
        _ = k * Lower.budgetPerElem (sfmBlockSize k) := by rw [sum_sfmBlockLen hk]
    have hup_cost := dyadicSFM.init_cost (k := k') (hk := hk') (fun b : Fin k' =>
      (shiftKeyEntry b (Lower.findMin ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt) ⟨0, sfmBlockLen_pos b⟩).val).key)
    have hup_bd := dyadic_upper_budget_le hk
    have huf_cost : (dyadicSFM.findMin (k := k') (hk := hk')
        (dyadicSFM.init (k := k') (hk := hk') (fun b : Fin k' =>
          (shiftKeyEntry b (Lower.findMin ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt) ⟨0, sfmBlockLen_pos b⟩).val).key)).val
        ⟨0, hk'⟩).cost ≤ 3 := by
      exact (dyadicSFM.findMin_spec _ _ ∅ ⟨0, hk'⟩ (validCuts_empty _) (dyadicSFM.init_valid _)).2
    have hud_cost : (dyadicSFM.descId (k := k') (hk := hk')
        (dyadicSFM.init (k := k') (hk := hk') (fun b : Fin k' =>
          (shiftKeyEntry b (Lower.findMin ((initLowerBlocksAux Lower keys k' (le_refl _)).val b b.isLt) ⟨0, sfmBlockLen_pos b⟩).val).key)).val
        ⟨0, hk'⟩).cost ≤ 2 := by
      exact (dyadicSFM.descId_spec _ _ ∅ ⟨0, hk'⟩ (validCuts_empty _) (dyadicSFM.init_valid _)).2
    have hmul_k' : k' * (Lower.findCost + 2) ≤ k * (Lower.findCost + 2) := Nat.mul_le_mul_right _ hk'_le
    have hmul_ov : blockedSplitOverhead Lower * (k - 1) ≤ k * blockedSplitOverhead Lower := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have h1 : k * (400 + Lower.findCost + blockedSplitOverhead Lower + Lower.budgetPerElem (sfmBlockSize k)) =
        400 * k + k * Lower.findCost + k * blockedSplitOverhead Lower + k * Lower.budgetPerElem (sfmBlockSize k) := by ring
    have h2 : k * (Lower.findCost + 2) = k * Lower.findCost + 2 * k := by ring
    dsimp only [k'] at *
    omega
  split_valid := by
    intro k hk st keys cuts pos hvc hval hpos0 hpos_not
    have hlookup : (blockedLookupOwner Lower st pos).val = intervalLo cuts pos.val :=
      blockedLookupOwner_val Lower st keys cuts pos hval
    obtain ⟨hkeys, hcuts, hblks, hup, hi_spec⟩ := hval
    subst hkeys; subst hcuts
    set B := sfmBlockSize k
    set k' := sfmNumBlocks k
    have hBpos := sfmBlockSize_pos k
    set b : Fin k' := ⟨pos.val / sfmBlockSize k, div_block_lt pos⟩
    set off : Fin (sfmBlockLen k b) := toBlockOff pos
    set offVal := off.val
    have hdiv_pos : b.val * B + offVal = pos.val := toBlockOff_add pos
    have hmod_pos := Nat.mod_lt pos.val hBpos
    have hb_mul : (b.val + 1) * B = b.val * B + B := by ring
    set lo := intervalLo st.cuts pos.val
    set hi := intervalHi k st.cuts pos.val pos.isLt
    have hcases := interval_insert_cases hpos0 pos.isLt hpos_not
    have hlo_lt : lo < pos.val := hcases.1
    have hhi_gt : pos.val < hi := hcases.2.1
    have hhi_le : hi ≤ k := intervalHi_le k st.cuts pos.val pos.isLt
    have hlookup' : (blockedLookupOwner Lower st pos).val = lo := hlookup
    have hownerHi : st.ownerHi lo = hi := (hi_spec pos).2.1
    set cuts' := insert pos.val st.cuts
    -- Unfold `blockedSplit` and analyze `stMid`
    unfold blockedSplit
    rw [Comp.bind_val', hlookup', sfm_bind_emit_val, hownerHi]
    have hbounds : lo < pos.val ∧ pos.val < hi ∧ hi ≤ k := ⟨hlo_lt, hhi_gt, hhi_le⟩
    simp only [hbounds, and_self, ↓reduceDIte]
    rw [Comp.bind_val', Comp.bind_val']
    set stMid : BlockedState Lower k hk := (blockedSplitMid Lower st pos lo hi).val
    have hmid_spec := blockedSplitMid_spec Lower st pos hvc hpos0 hpos_not hblks hup
    have hmid_inv :
        stMid.keys = st.keys ∧ stMid.cuts = cuts' ∧
        (∀ b' : Fin k',
          (stMid.isSplitBlock b' = true ↔ (blockLowerCuts k cuts' b').Nonempty) ∧
          Lower.Valid (stMid.lower b') (blockLocalKeys st.keys b') (blockLowerCuts k cuts' b') ∧
          (stMid.isSplitBlock b' = false → stMid.blockMinEntry b' = wholeBlockMin st.keys b')) ∧
        dyadicSFM.Valid stMid.upper (upperProxyKeys st.keys) (blockUpperCuts k cuts') ∧
        stMid.ownerOfLower = st.ownerOfLower ∧ stMid.ownerOfUpper = st.ownerOfUpper ∧
        stMid.ownerHi = st.ownerHi ∧ stMid.ownerMin = st.ownerMin ∧
        (∀ b' : Fin k', b' ≠ b → stMid.isSplitBlock b' = st.isSplitBlock b' ∧ blockLowerCuts k cuts' b' = blockLowerCuts k st.cuts b') :=
      ⟨hmid_spec.1, hmid_spec.2.1, hmid_spec.2.2.1, hmid_spec.2.2.2.1, hmid_spec.2.2.2.2.1,
       hmid_spec.2.2.2.2.2.1, hmid_spec.2.2.2.2.2.2.1, hmid_spec.2.2.2.2.2.2.2.1, hmid_spec.2.2.2.2.2.2.2.2.1⟩
    -- Now apply `registerBlockedInterval_spec` twice: for `[lo, pos.val)` and `[pos.val, hi)`!
    have hl_mem' : lo = 0 ∨ lo ∈ cuts' := by
      rcases intervalLo_mem st.cuts pos.val with h0 | hm; exact Or.inl h0; exact Or.inr (Finset.mem_insert_of_mem hm)
    have hp_mem' : pos.val = k ∨ pos.val ∈ cuts' := Or.inr (Finset.mem_insert_self _ _)
    have hr_mem' : hi = k ∨ hi ∈ cuts' := by
      rcases intervalHi_mem k st.cuts pos.val pos.isLt with hk' | hm; exact Or.inl hk'; exact Or.inr (Finset.mem_insert_of_mem hm)
    have hnoL : ∀ c ∈ cuts', ¬ (lo < c ∧ c < pos.val) := by
      intro c hc ⟨h1, h2⟩
      rcases Finset.mem_insert.mp hc with rfl | hmc
      · omega
      · exact no_cut_inside k st.cuts pos.val pos.isLt c hmc ⟨h1, lt_trans h2 hhi_gt⟩
    have hnoR : ∀ c ∈ cuts', ¬ (pos.val < c ∧ c < hi) := by
      intro c hc ⟨h1, h2⟩
      rcases Finset.mem_insert.mp hc with rfl | hmc
      · omega
      · exact no_cut_inside k st.cuts pos.val pos.isLt c hmc ⟨lt_trans hlo_lt h1, h2⟩
    have hreg1 := registerBlockedInterval_spec Lower stMid st.keys cuts' lo pos.val hlo_lt (le_of_lt pos.isLt)
      hl_mem' (Or.inr (Finset.mem_insert_self _ _)) hnoL hmid_inv.1 hmid_inv.2.1 hmid_inv.2.2.1 hmid_inv.2.2.2.1
    set st1 := (registerBlockedInterval Lower stMid lo pos.val hlo_lt (le_of_lt pos.isLt)).val
    have hblks1 : ∀ b' : Fin k',
        (st1.isSplitBlock b' = true ↔ (blockLowerCuts k cuts' b').Nonempty) ∧
        Lower.Valid (st1.lower b') (blockLocalKeys st.keys b') (blockLowerCuts k cuts' b') ∧
        (st1.isSplitBlock b' = false → st1.blockMinEntry b' = wholeBlockMin st.keys b') := by
      intro b'; rw [hreg1.2.2.1, hreg1.2.2.2.1, hreg1.2.2.2.2.1]; exact hmid_inv.2.2.1 b'
    have hup1 : dyadicSFM.Valid st1.upper (upperProxyKeys st.keys) (blockUpperCuts k cuts') := by
      rw [hreg1.2.2.2.2.2.1]; exact hmid_inv.2.2.2.1
    have hreg2 := registerBlockedInterval_spec Lower st1 st.keys cuts' pos.val hi hhi_gt hhi_le
      (Or.inr (Finset.mem_insert_self _ _)) hr_mem' hnoR hreg1.1 hreg1.2.1 hblks1 hup1
    set st2 := (registerBlockedInterval Lower st1 pos.val hi hhi_gt hhi_le).val
    refine ⟨hreg2.1, hreg2.2.1, ?_, ?_, ?_⟩
    · intro b'; rw [hreg2.2.2.1, hreg2.2.2.2.1, hreg2.2.2.2.2.1]; exact hblks1 b'
    · rw [hreg2.2.2.2.2.2.1]; exact hup1
    · intro j
      by_cases hjout : j.val < lo ∨ hi ≤ j.val
      · have ⟨hlo', hhi'⟩ := hcases.2.2.1 j.val j.isLt hjout
        have hreg2_out := hreg2.2.2.2.2.2.2.2.2.2 j (by rcases hjout with h1 | h2; exact Or.inl (by omega); exact Or.inr h2)
        have hreg1_out := hreg1.2.2.2.2.2.2.2.2.2 j (by rcases hjout with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
        have hjs := hi_spec j
        -- Show block `bj = j / B` was untouched (not newly split, and if whole its upper interval didn't change!)
        let bj : Fin (sfmNumBlocks k) := ⟨j.val / sfmBlockSize k, div_block_lt j⟩
        let offj : Fin (sfmBlockLen k bj) := toBlockOff j
        have howner_mid :
            (if stMid.isSplitBlock bj then stMid.ownerOfLower bj (intervalLo (blockLowerCuts k cuts' bj) offj.val)
             else stMid.ownerOfUpper (intervalLo (blockUpperCuts k cuts') bj.val)) =
            (if st.isSplitBlock bj then st.ownerOfLower bj (intervalLo (blockLowerCuts k st.cuts bj) offj.val)
             else st.ownerOfUpper (intervalLo (blockUpperCuts k st.cuts) bj.val)) := by
          rw [hmid_inv.2.2.2.2.1, hmid_inv.2.2.2.2.2.1]
          by_cases hbj : bj = b
          · -- `j` is in block `b` AND `j ∉ [lo, hi)`: then `b` MUST already have been split!
            have hwas_sp : st.isSplitBlock bj = true := by
              by_contra hnot
              have hsp_f : st.isSplitBlock bj = false := Bool.eq_false_iff.mpr hnot
              have hwhole : ¬ (blockLowerCuts k st.cuts bj).Nonempty := fun h => by
                have := (hblks bj).1.mpr h; rw [hsp_f] at this; cases this
              have hbj_val : bj.val = b.val := congrArg Fin.val hbj
              have hpos_in_bj : bj.val * sfmBlockSize k ≤ pos.val ∧ pos.val < bj.val * sfmBlockSize k + sfmBlockLen k bj := by
                rw [hbj]; exact block_bounds pos
              have hlo_le : lo ≤ bj.val * sfmBlockSize k := by
                rcases intervalLo_mem st.cuts pos.val with h0 | hmem
                · change intervalLo st.cuts pos.val ≤ _; omega
                · by_contra hgt; push Not at hgt
                  exact hwhole ⟨lo - bj.val * sfmBlockSize k, Finset.mem_image.mpr ⟨lo, Finset.mem_filter.mpr ⟨hmem, hgt, by omega⟩, rfl⟩⟩
              have hhi_ge : bj.val * sfmBlockSize k + sfmBlockLen k bj ≤ hi := by
                rcases intervalHi_mem k st.cuts pos.val pos.isLt with hk' | hmem
                · have := block_end_le_k bj; omega
                · by_contra hlt; push Not at hlt
                  exact hwhole ⟨hi - bj.val * sfmBlockSize k, Finset.mem_image.mpr ⟨hi, Finset.mem_filter.mpr ⟨hmem, by omega, hlt⟩, rfl⟩⟩
              have hj_in_b : bj.val * sfmBlockSize k ≤ j.val ∧ j.val < bj.val * sfmBlockSize k + sfmBlockLen k bj :=
                block_bounds j
              omega
            have hmid_sp : stMid.isSplitBlock bj = true := by
              apply (hmid_inv.2.2.1 bj).1.mpr
              have ⟨c, hc⟩ := (hblks bj).1.mp hwas_sp
              obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hc
              have ⟨hg_in, h1, h2⟩ := Finset.mem_filter.mp hg
              exact ⟨g - bj.val * sfmBlockSize k, Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hg_in, h1, h2⟩, rfl⟩⟩
            simp only [hwas_sp, hmid_sp, ↓reduceIte]
            congr 1
            have h1 := (lower_interval_eq cuts' bj offj).1
            have h2 := (lower_interval_eq st.cuts bj offj).1
            have hgj : bj.val * sfmBlockSize k + offj.val = j.val := toBlockOff_add j
            simp only [hgj, hlo'] at h1
            simp only [hgj] at h2
            omega
          · have ⟨hsp_eq, hlow_eq⟩ := hmid_inv.2.2.2.2.2.2.2.2 bj hbj
            rw [hsp_eq, hlow_eq]
            by_cases hsp : st.isSplitBlock bj = true
            · simp [hsp]
            · have hsp_f : st.isSplitBlock bj = false := Bool.eq_false_iff.mpr hsp
              simp only [hsp_f, Bool.false_eq_true, ↓reduceIte]
              congr 1
              -- `bj` is whole and contains `j ∉ [lo, hi)`; its live interval `[lo_j, hi_j)` is unchanged,
              -- so its `firstWhole` in `blockUpperCuts` is unchanged!
              have hup_old := upper_interval_of_whole st.cuts
                (lt_of_le_of_lt (intervalLo_le st.cuts j.val) (lt_intervalHi k st.cuts j.val j.isLt))
                (intervalHi_le k st.cuts j.val j.isLt)
                (intervalLo_mem st.cuts j.val) (intervalHi_mem k st.cuts j.val j.isLt)
                (no_cut_inside k st.cuts j.val j.isLt)
              have hup_new := upper_interval_of_whole cuts'
                (lt_of_le_of_lt (intervalLo_le cuts' j.val) (lt_intervalHi k cuts' j.val j.isLt))
                (intervalHi_le k cuts' j.val j.isLt)
                (intervalLo_mem cuts' j.val) (intervalHi_mem k cuts' j.val j.isLt)
                (no_cut_inside k cuts' j.val j.isLt)
              -- Show `bL_j` has same `isSplitBlock` in `cuts'` and `st.cuts`!
              set loj := intervalLo st.cuts j.val
              set bLj : Fin k' := ⟨loj / B, div_block_lt ⟨loj, lt_of_le_of_lt (intervalLo_le _ _) j.isLt⟩⟩
              set bRj : Fin k' := ⟨(intervalHi k st.cuts j.val j.isLt - 1) / B,
                div_block_lt ⟨intervalHi k st.cuts j.val j.isLt - 1, by have := intervalHi_le k st.cuts j.val j.isLt; have := lt_intervalHi k st.cuts j.val j.isLt; omega⟩⟩
              have hbLj_sp : (blockLowerCuts k cuts' bLj).Nonempty ↔ (blockLowerCuts k st.cuts bLj).Nonempty := by
                by_cases hbe : bLj = b
                · have hne_old : (blockLowerCuts k st.cuts bLj).Nonempty := by
                    by_contra hwhole
                    have hpos_in_bLj : bLj.val * sfmBlockSize k ≤ pos.val ∧ pos.val < bLj.val * sfmBlockSize k + sfmBlockLen k bLj := by
                      rw [hbe]; exact block_bounds pos
                    have hlo_le : lo ≤ bLj.val * sfmBlockSize k := by
                      rcases intervalLo_mem st.cuts pos.val with h0 | hmem
                      · change intervalLo st.cuts pos.val ≤ _; omega
                      · by_contra hgt; push Not at hgt
                        exact hwhole ⟨lo - bLj.val * sfmBlockSize k, Finset.mem_image.mpr ⟨lo, Finset.mem_filter.mpr ⟨hmem, hgt, by omega⟩, rfl⟩⟩
                    have hhi_ge : bLj.val * sfmBlockSize k + sfmBlockLen k bLj ≤ hi := by
                      rcases intervalHi_mem k st.cuts pos.val pos.isLt with hk' | hmem
                      · have := block_end_le_k bLj; omega
                      · by_contra hlt; push Not at hlt
                        exact hwhole ⟨hi - bLj.val * sfmBlockSize k, Finset.mem_image.mpr ⟨hi, Finset.mem_filter.mpr ⟨hmem, by omega, hlt⟩, rfl⟩⟩
                    have hloj_in_b : bLj.val * sfmBlockSize k ≤ loj ∧ loj < bLj.val * sfmBlockSize k + sfmBlockLen k bLj :=
                      block_bounds ⟨loj, lt_of_le_of_lt (intervalLo_le _ _) j.isLt⟩
                    have hloj_in : lo ≤ loj ∧ loj < hi := ⟨by omega, by omega⟩
                    have hloj_lt_k : loj < k := lt_of_le_of_lt (intervalLo_le st.cuts j.val) j.isLt
                    have hhi_eq_j_loj : intervalHi k st.cuts loj hloj_lt_k = intervalHi k st.cuts j.val j.isLt :=
                      (interval_eq_of_mem (cuts := st.cuts) j.isLt hloj_lt_k (le_refl _)
                        (lt_of_le_of_lt (intervalLo_le st.cuts j.val) (lt_intervalHi k st.cuts j.val j.isLt))).2
                    have hhi_pos := (interval_eq_of_mem (cuts := st.cuts) pos.isLt hloj_lt_k hloj_in.1 hloj_in.2).2
                    have hhi_j_eq : intervalHi k st.cuts j.val j.isLt = hi := by
                      rw [← hhi_eq_j_loj, hhi_pos]
                    have := intervalLo_le st.cuts j.val
                    have := lt_intervalHi k st.cuts j.val j.isLt
                    omega
                  refine ⟨fun _ => hne_old, fun ⟨c, hc⟩ => ?_⟩
                  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hc
                  have ⟨hg_in, h1, h2⟩ := Finset.mem_filter.mp hg
                  exact ⟨g - bLj.val * sfmBlockSize k, Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hg_in, h1, h2⟩, rfl⟩⟩
                · rw [(hmid_inv.2.2.2.2.2.2.2.2 bLj hbe).2]
              have hbj_whole : ¬ (blockLowerCuts k st.cuts bj).Nonempty := fun h => by
                have := (hblks bj).1.mpr h; rw [hsp_f] at this; cases this
              have h1_old : (if decide (blockLowerCuts k st.cuts bLj).Nonempty then bLj.val + 1 else bLj.val) ≤ bj.val := by
                have hle : bLj.val ≤ bj.val := Nat.div_le_div_right (intervalLo_le _ _)
                split_ifs with hspL
                · have hne : bj ≠ bLj := fun h => hbj_whole (h ▸ of_decide_eq_true hspL)
                  have : bLj.val ≠ bj.val := fun h => hne (Fin.ext h.symm); omega
                · exact hle
              have h2_old : bj.val < (if decide (blockLowerCuts k st.cuts bRj).Nonempty then bRj.val else bRj.val + 1) := by
                have hle : bj.val ≤ bRj.val := Nat.div_le_div_right (by have := lt_intervalHi k st.cuts j.val j.isLt; omega)
                split_ifs with hspR
                · have hne : bj ≠ bRj := fun h => hbj_whole (h ▸ of_decide_eq_true hspR)
                  have : bj.val ≠ bRj.val := fun h => hne (Fin.ext h); omega
                · omega
              have hdec : decide (blockLowerCuts k cuts' bLj).Nonempty = decide (blockLowerCuts k st.cuts bLj).Nonempty :=
                Bool.eq_iff_iff.mpr (by simpa using hbLj_sp)
              have h1_new : (if decide (blockLowerCuts k cuts' bLj).Nonempty then bLj.val + 1 else bLj.val) ≤ bj.val := by
                rw [hdec]; exact h1_old
              have h2_new : bj.val < (if decide (blockLowerCuts k cuts' bRj).Nonempty then bRj.val else bRj.val + 1) := by
                have hle : bj.val ≤ bRj.val := Nat.div_le_div_right (by have := lt_intervalHi k st.cuts j.val j.isLt; omega)
                split_ifs with hspR
                · have hne : bj ≠ bRj := fun h => by
                    rw [← hlow_eq] at hbj_whole; exact hbj_whole (h ▸ of_decide_eq_true hspR)
                  have : bj.val ≠ bRj.val := fun h => hne (Fin.ext h); omega
                · omega
              have hres_old := (hup_old.2.2 bj h1_old h2_old).2.1
              have hres_new := (hup_new.2.2 bj (by simpa [hlo'] using h1_new) (by simpa [hhi'] using h2_new)).2.1
              rw [hres_old, hres_new]
              dsimp only [bLj, B, loj] at hdec
              simp only [hlo']
              dsimp only [loj]
              rw [hdec]
        dsimp only at hreg2_out hreg1_out howner_mid ⊢
        rw [hreg2_out.1, hreg1_out.1, howner_mid, hlo', hhi', hjs.1]
        refine ⟨rfl, ?_, ?_⟩
        · rw [← hlo', hreg2_out.2.1, hreg1_out.2.1, hmid_inv.2.2.2.2.2.2.1, hlo', hjs.2.1]
        · rw [← hlo', hreg2_out.2.2, hreg1_out.2.2, hmid_inv.2.2.2.2.2.2.2.1, hlo', hjs.2.2]
          unfold specFindMin; simp only [hlo', hhi']
      · by_cases hjp : j.val < pos.val
        · -- `j ∈ [lo, pos.val)`
          have ⟨hlo', hhi'⟩ := hcases.2.2.2.1 j.val j.isLt (by omega) hjp
          have hreg2_out := hreg2.2.2.2.2.2.2.2.2.2 j (Or.inl hjp)
          have hreg1_in := hreg1.2.2.2.2.2.2.1 j (by omega) hjp
          dsimp only at hreg2_out hreg1_in ⊢
          rw [hreg2_out.1, hreg1_in, hlo', hhi']
          refine ⟨rfl, ?_, ?_⟩
          · rw [← hlo', hreg2_out.2.1, hlo', hreg1.2.2.2.2.2.2.2.1]
          · rw [← hlo', hreg2_out.2.2, hlo', hreg1.2.2.2.2.2.2.2.2.1]
            unfold specFindMin; simp only [hlo', hhi']; rfl
        · -- `j ∈ [pos.val, hi)`
          have ⟨hlo', hhi'⟩ := hcases.2.2.2.2 j.val j.isLt (by omega) (by omega)
          have hreg2_in := hreg2.2.2.2.2.2.2.1 j (by omega) (by omega)
          dsimp only at hreg2_in ⊢
          rw [hreg2_in, hlo', hhi']
          refine ⟨rfl, hreg2.2.2.2.2.2.2.2.1, ?_⟩
          rw [hreg2.2.2.2.2.2.2.2.2.1]
          unfold specFindMin; simp only [hlo', hhi']; rfl
  split_cost := by
    intro k hk st keys cuts pos hvc hval hpos0 hpos_not
    have hlookup_cost : (blockedLookupOwner Lower st pos).cost ≤ 3 + max Lower.descCost dyadicSFM.descCost :=
      blockedLookupOwner_cost Lower st keys cuts pos hval
    have hlookup_val : (blockedLookupOwner Lower st pos).val = intervalLo cuts pos.val :=
      blockedLookupOwner_val Lower st keys cuts pos hval
    obtain ⟨hkeys, hcuts, hblks, hup, hi_spec⟩ := hval
    subst hkeys; subst hcuts
    set k' := sfmNumBlocks k
    set lo := intervalLo st.cuts pos.val
    set hi := intervalHi k st.cuts pos.val pos.isLt
    have hcases := interval_insert_cases hpos0 pos.isLt hpos_not
    have hlo_lt : lo < pos.val := hcases.1
    have hhi_gt : pos.val < hi := hcases.2.1
    have hhi_le : hi ≤ k := intervalHi_le k st.cuts pos.val pos.isLt
    have hcard_lt : st.cuts.card < k - 1 := by
      have h1 := validCuts_card_le (validCuts_insert hvc hpos0 pos.isLt)
      rw [Finset.card_insert_of_notMem hpos_not] at h1; omega
    have hcard_sub : k - 1 - (insert pos.val st.cuts).card + 1 = k - 1 - st.cuts.card := by
      rw [Finset.card_insert_of_notMem hpos_not]; omega
    have hlookup_val' : (blockedLookupOwner Lower st pos).val = lo := hlookup_val
    have hownerHi : st.ownerHi lo = hi := (hi_spec pos).2.1
    set cuts' := insert pos.val st.cuts
    -- Unfold `blockedSplit` and `blockedRemCost`
    unfold blockedSplit blockedRemCost
    rw [Comp.bind_cost', Comp.bind_val', hlookup_val', sfm_bind_emit_cost, sfm_bind_emit_val, hownerHi]
    have hbounds : lo < pos.val ∧ pos.val < hi ∧ hi ≤ k := ⟨hlo_lt, hhi_gt, hhi_le⟩
    simp only [hbounds, and_self, ↓reduceDIte]
    rw [Comp.bind_cost', Comp.bind_val', Comp.bind_cost', Comp.bind_val']
    set stMidComp : Comp (BlockedState Lower k hk) := blockedSplitMid Lower st pos lo hi
    have hmid_spec := blockedSplitMid_spec Lower st pos hvc hpos0 hpos_not hblks hup
    have hmid_cost_and_valid :
        stMidComp.val.cuts = cuts' ∧
        (∀ b' : Fin k', Lower.Valid (stMidComp.val.lower b') (blockLocalKeys st.keys b') (blockLowerCuts k cuts' b')) ∧
        dyadicSFM.Valid stMidComp.val.upper (upperProxyKeys st.keys) (blockUpperCuts k cuts') ∧
        stMidComp.cost + dyadicSFM.remCost stMidComp.val.upper +
          ∑ b' : Fin k', Lower.remCost (stMidComp.val.lower b') ≤
          5 + dyadicSFM.remCost st.upper + ∑ b' : Fin k', Lower.remCost (st.lower b') :=
      ⟨hmid_spec.2.1, fun b' => (hmid_spec.2.2.1 b').2.1, hmid_spec.2.2.2.1, hmid_spec.2.2.2.2.2.2.2.2.2⟩
    -- Bound the two `registerBlockedInterval` calls
    have hreg1_cost := registerBlockedInterval_cost_le Lower stMidComp.val lo pos.val hlo_lt (le_of_lt pos.isLt)
      st.keys cuts' hmid_cost_and_valid.2.1 hmid_cost_and_valid.2.2.1
    set st1 := (registerBlockedInterval Lower stMidComp.val lo pos.val hlo_lt (le_of_lt pos.isLt)).val
    have hst1_eq : st1.cuts = cuts' ∧ st1.upper = stMidComp.val.upper ∧ st1.lower = stMidComp.val.lower := by
      dsimp only [st1, registerBlockedInterval, Comp.bind, Comp.emit, Comp.pure]
      exact ⟨hmid_cost_and_valid.1, rfl, rfl⟩
    have hreg2_cost := registerBlockedInterval_cost_le Lower st1 pos.val hi hhi_gt hhi_le
      st.keys cuts' (by rw [hst1_eq.2.2]; exact hmid_cost_and_valid.2.1) (by rw [hst1_eq.2.1]; exact hmid_cost_and_valid.2.2.1)
    set st2 := (registerBlockedInterval Lower st1 pos.val hi hhi_gt hhi_le).val
    have hst2_eq : st2.cuts = cuts' ∧ st2.upper = stMidComp.val.upper ∧ st2.lower = stMidComp.val.lower := by
      dsimp only [st2, registerBlockedInterval, Comp.bind, Comp.emit, Comp.pure]
      exact hst1_eq
    rw [hst2_eq.1, hst2_eq.2.1, hst2_eq.2.2]
    have hmul_sub : blockedSplitOverhead Lower * (k - 1 - st.cuts.card) =
        blockedSplitOverhead Lower * (k - 1 - cuts'.card) + blockedSplitOverhead Lower := by
      rw [← hcard_sub]; ring
    have hov : 1 + (3 + max Lower.descCost dyadicSFM.descCost) + 5 +
        2 * (16 + 2 * Lower.descCost + 2 * Lower.findCost + dyadicSFM.descCost + dyadicSFM.findCost) ≤
        blockedSplitOverhead Lower := by
      unfold blockedSplitOverhead; omega
    have hmc := hmid_cost_and_valid.2.2.2
    dsimp only [k'] at *
    omega
  decrease_valid := by
    intro k hk st keys cuts i val hvc hval
    have hlookup : (blockedLookupOwner Lower st i).val = intervalLo cuts i.val :=
      blockedLookupOwner_val Lower st keys cuts i hval
    obtain ⟨hkeys, hcuts, hblks, hup, hi_spec⟩ := hval
    subst hkeys; subst hcuts
    set k' := sfmNumBlocks k
    have hBpos := sfmBlockSize_pos k
    let b : Fin k' := ⟨i.val / sfmBlockSize k, div_block_lt i⟩
    let off : Fin (sfmBlockLen k b) := toBlockOff i
    set keys' := Function.update st.keys i (min (st.keys i) val)
    have hloc_upd : blockLocalKeys keys' b = Function.update (blockLocalKeys st.keys b) off (min (blockLocalKeys st.keys b off) val) := by
      funext o
      unfold blockLocalKeys keys'
      by_cases ho : o = off
      · subst ho
        have hidx : (⟨b.val * sfmBlockSize k + off.val, by have := off.isLt; have := block_end_le_k b; omega⟩ : Fin k) = i := by
          ext; exact toBlockOff_add i
        simp only [hidx, Function.update_self]
      · have hidx : (⟨b.val * sfmBlockSize k + o.val, by have := o.isLt; have := block_end_le_k b; omega⟩ : Fin k) ≠ i := by
          intro heq; apply ho; ext
          have h1 := congrArg Fin.val heq
          have hadd := toBlockOff_add i
          dsimp only [b, off] at h1 ⊢; omega
        simp only [Function.update_of_ne ho, Function.update_of_ne hidx]
    have hloc_other : ∀ b' : Fin k', b' ≠ b → blockLocalKeys keys' b' = blockLocalKeys st.keys b' := by
      intro b' hne; funext o; unfold blockLocalKeys keys'
      have hidx : (⟨b'.val * sfmBlockSize k + o.val, by have := o.isLt; have := block_end_le_k b'; omega⟩ : Fin k) ≠ i := by
        intro heq; apply hne; ext
        have h1 := congrArg Fin.val heq
        have ho_lt := lt_of_lt_of_le o.isLt (sfmBlockLen_le b')
        have hdiv : (b'.val * sfmBlockSize k + o.val) / sfmBlockSize k = b'.val := by
          rw [mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt ho_lt, add_zero]
        dsimp only [b]; rw [← h1]; exact hdiv.symm
      simp only [Function.update_of_ne hidx]
    have hwb_b : wholeBlockMin keys' b = min (wholeBlockMin st.keys b) ⟨val, i⟩ := by
      unfold wholeBlockMin keys'
      have hb := block_bounds i
      exact rangeMin_decrease_in st.keys _ _ i val hb.1 hb.2
    have hwb_other : ∀ b' : Fin k', b' ≠ b → wholeBlockMin keys' b' = wholeBlockMin st.keys b' := by
      intro b' hne; unfold wholeBlockMin keys'
      apply rangeMin_decrease_out
      rintro ⟨h1, h2⟩
      apply hne; ext
      have hlen := sfmBlockLen_le b'
      have hdiv_i : i.val / sfmBlockSize k = b'.val := by
        have hlt : i.val < (b'.val + 1) * sfmBlockSize k := by
          have : (b'.val + 1) * sfmBlockSize k = b'.val * sfmBlockSize k + sfmBlockSize k := by ring
          omega
        have hge : b'.val ≤ i.val / sfmBlockSize k := (Nat.le_div_iff_mul_le hBpos).mpr h1
        have hlt' : i.val / sfmBlockSize k < b'.val + 1 := (Nat.div_lt_iff_lt_mul hBpos).mpr hlt
        omega
      dsimp only [b]; exact hdiv_i.symm
    have hproxy_upd : upperProxyKeys keys' =
        Function.update (upperProxyKeys st.keys) b (min (upperProxyKeys st.keys b) val) := by
      funext b'
      unfold upperProxyKeys
      by_cases hbe : b' = b
      · subst hbe
        rw [Function.update_self, hwb_b]
        by_cases hle : wholeBlockMin st.keys b ≤ ⟨val, i⟩
        · rw [min_eq_left hle]
          have hk_le : (wholeBlockMin st.keys b).key ≤ val := by
            rw [KeyEntry.le_iff] at hle; rcases hle with h | ⟨h, _⟩; exact le_of_lt h; exact le_of_eq h
          rw [min_eq_left hk_le]
        · rw [min_eq_right (le_of_not_ge hle)]
          have hk_ge : val ≤ (wholeBlockMin st.keys b).key := by
            have hge := le_of_not_ge hle
            rw [KeyEntry.le_iff] at hge; rcases hge with h | ⟨h, _⟩; exact le_of_lt h; exact le_of_eq h
          rw [min_eq_right hk_ge]
      · rw [Function.update_of_ne hbe, hwb_other b' hbe]
    unfold blockedDecrease BlockedValid
    rw [sfm_bind_emit_val, Comp.bind_val', KeyEntry.compWithTopMin_val, sfm_bind_emit_val,
      Comp.bind_val', Comp.bind_val', sfm_bind_emit_val, Comp.bind_val', Comp.bind_val',
      hlookup, sfm_bind_emit_val, Comp.bind_val', KeyEntry.compMin_val, Comp.emit_val]
    dsimp only
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro b'
      by_cases hbe : b' = ⟨i.val / sfmBlockSize k, div_block_lt i⟩
      · subst hbe
        simp only [↓reduceDIte]
        refine ⟨(hblks b).1, ?_, ?_⟩
        · rw [hloc_upd]
          exact Lower.decrease_valid (st.lower b) (blockLocalKeys st.keys b) (blockLowerCuts k st.cuts b) off val
            (blockLowerCuts_valid st.cuts b) (hblks b).2.1
        · intro hsp_f
          simp only [hsp_f, Bool.false_eq_true, ↓reduceIte]
          rw [sfm_bind_emit_val, Comp.bind_val', KeyEntry.compMin_val, Comp.pure_val, Function.update_self]
          rw [(hblks b).2.2 hsp_f, hwb_b]
      · rw [dite_eq_right_of_eq_false (eq_false hbe), hloc_other b' hbe]
        refine ⟨(hblks b').1, (hblks b').2.1, fun hsp_f => ?_⟩
        rw [hwb_other b' hbe, ← (hblks b').2.2 hsp_f]
        by_cases hsp_b : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = true
        · simp only [hsp_b, ↓reduceIte, Comp.pure_val]
        · have hsp_bf : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = false :=
            Bool.eq_false_iff.mpr hsp_b
          simp only [hsp_bf, Bool.false_eq_true, ↓reduceIte]
          rw [sfm_bind_emit_val, Comp.bind_val', Comp.pure_val, Function.update_of_ne hbe]
    · rw [hproxy_upd]
      exact dyadicSFM.decrease_valid st.upper (upperProxyKeys st.keys) (blockUpperCuts k st.cuts) b val
        (blockUpperCuts_valid k st.cuts) hup
    · intro j
      have hjs := hi_spec j
      refine ⟨hjs.1, hjs.2.1, ?_⟩
      by_cases hsame : intervalLo st.cuts j.val = intervalLo st.cuts i.val
      · rw [hsame, Function.update_self, ← hsame, hjs.2.2]
        have hhi_eq : intervalHi k st.cuts j.val j.isLt = intervalHi k st.cuts i.val i.isLt := by
          have hi_in : intervalLo st.cuts j.val ≤ i.val ∧ i.val < intervalHi k st.cuts j.val j.isLt := by
            refine ⟨by rw [hsame]; exact intervalLo_le st.cuts i.val, ?_⟩
            by_contra hge; push Not at hge
            rcases intervalHi_mem k st.cuts j.val j.isLt with hk' | hm
            · have := i.isLt; omega
            · have := le_intervalLo_of_mem hm hge; have := lt_intervalHi k st.cuts j.val j.isLt
              have := intervalLo_le st.cuts j.val; omega
          exact (interval_eq_of_mem j.isLt i.isLt hi_in.1 hi_in.2).2.symm
        unfold specFindMin
        have hi_in : intervalLo st.cuts j.val ≤ i.val ∧ i.val < intervalHi k st.cuts j.val j.isLt := by
          rw [hsame, hhi_eq]; exact ⟨intervalLo_le _ _, lt_intervalHi _ _ _ _⟩
        exact (rangeMin_decrease_in st.keys _ _ i val hi_in.1 hi_in.2).symm
      · rw [Function.update_of_ne hsame, hjs.2.2]
        have hout : ¬ (intervalLo st.cuts j.val ≤ i.val ∧ i.val < intervalHi k st.cuts j.val j.isLt) := by
          intro hin; exact hsame (interval_eq_of_mem j.isLt i.isLt hin.1 hin.2).1.symm
        unfold specFindMin
        exact (rangeMin_decrease_out st.keys _ _ i val hout).symm
  decrease_cost := by
    intro k hk st keys cuts i val hvc hval
    have hlookup_cost : (blockedLookupOwner Lower st i).cost ≤ 3 + max Lower.descCost dyadicSFM.descCost :=
      blockedLookupOwner_cost Lower st keys cuts i hval
    obtain ⟨hkeys, hcuts, hblks, hup, _⟩ := hval
    subst hkeys; subst hcuts
    let k' := sfmNumBlocks k
    let b : Fin k' := ⟨i.val / sfmBlockSize k, div_block_lt i⟩
    let off : Fin (sfmBlockLen k b) := toBlockOff i
    have hlow_dc := Lower.decrease_cost (st.lower b) (blockLocalKeys st.keys b) (blockLowerCuts k st.cuts b) off val
      (blockLowerCuts_valid st.cuts b) (hblks b).2.1
    have hup_dc := dyadicSFM.decrease_cost st.upper (upperProxyKeys st.keys) (blockUpperCuts k st.cuts) b val
      (blockUpperCuts_valid k st.cuts) hup
    unfold blockedDecrease blockedRemCost
    rw [sfm_bind_emit_cost, sfm_bind_emit_val, Comp.bind_cost', Comp.bind_val',
      KeyEntry.compWithTopMin_cost, KeyEntry.compWithTopMin_val,
      sfm_bind_emit_cost, sfm_bind_emit_val,
      Comp.bind_cost', Comp.bind_val', Comp.bind_cost', Comp.bind_val',
      sfm_bind_emit_cost, sfm_bind_emit_val,
      Comp.bind_cost', Comp.bind_val', Comp.bind_cost', Comp.bind_val',
      sfm_bind_emit_cost, sfm_bind_emit_val,
      Comp.bind_cost', Comp.bind_val', KeyEntry.compMin_cost, KeyEntry.compMin_val,
      Comp.emit_cost, Comp.emit_val]
    constructor
    · by_cases hsp : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = true
      · simp only [hsp, ↓reduceIte, Comp.pure_cost]; dsimp only [b, off, k'] at *; omega
      · have hsp_f : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ = false := by
          cases h : st.isSplitBlock ⟨i.val / sfmBlockSize k, div_block_lt i⟩ <;> simp_all
        simp only [hsp_f, Bool.false_eq_true, ↓reduceIte]
        rw [sfm_bind_emit_cost, Comp.bind_cost', KeyEntry.compMin_cost, Comp.pure_cost]
        dsimp only [b, off, k'] at *; omega
    · have hsum_le : ∑ b' : Fin k', Lower.remCost (if h : b' = b then h ▸ (Lower.decrease (st.lower b) off val).val else st.lower b') ≤
          ∑ b' : Fin k', Lower.remCost (st.lower b') := by
        apply Finset.sum_le_sum; intro b' _
        by_cases hbe : b' = b
        · subst hbe; simp only [↓reduceDIte]; exact hlow_dc.2
        · simp [hbe]
      dsimp only [b, off, k'] at *
      omega
  findMin_spec := by
    intro k hk st keys cuts i _ hval
    have hlv := blockedLookupOwner_val Lower st keys cuts i hval
    have hlc := blockedLookupOwner_cost Lower st keys cuts i hval
    obtain ⟨hkeys, hcuts, _, _, hi_spec⟩ := hval
    subst hkeys; subst hcuts
    unfold blockedFindMin
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, hlv]
    exact ⟨(hi_spec i).2.2, by omega⟩
  descId_spec := by
    intro k hk st keys cuts i _ hval
    exact ⟨blockedLookupOwner_val Lower st keys cuts i hval,
      blockedLookupOwner_cost Lower st keys cuts i hval⟩

end Blocking

/-! ## Section 6: Two-Level Blocking and Main Theorems (Lemmas 3.10 and 3.11) -/

/-- First blocking step: dyadic upper structure + dyadic lower structures
(`O(k (1 + log log (k + 4)))` aggregate init + splits, `O(1)` decrease/query). -/
noncomputable def blocked1SFM : SFMFamily := blockedSFM dyadicSFM

/-- Second blocking step (Lemma 3.11 / `lem:sequences`): dyadic upper structure
+ `blocked1SFM` lower structures (`O(k τ(k))` aggregate init + splits,
worst-case `O(1)` decrease/query/descriptor lookup). -/
noncomputable def splitFindminSFM : SFMFamily := blockedSFM blocked1SFM

private theorem dyadicSFM_decCost : dyadicSFM.decCost = 18 := rfl
private theorem dyadicSFM_findCost : dyadicSFM.findCost = 3 := rfl
private theorem dyadicSFM_descCost : dyadicSFM.descCost = 2 := rfl
private theorem dyadicSFM_budgetPerElem (k : ℕ) : dyadicSFM.budgetPerElem k = 80 * (1 + Nat.clog 2 k) := rfl

/-- **Lemma 3.10 (`lem:dyadic-minima`)**: Exact correctness and `O(k (1 + log k))`
aggregate init+split cost plus `O(1)` per decrease and query. -/
theorem dyadic_splitFindmin_spec {k : ℕ} (hk : 1 ≤ k)
    (keys : Fin k → WithTop ℝ) (ops : List (SFMOp k)) (hv : ValidOps ∅ ops) :
    (dyadicSFM.runSequence hk keys ops).val = specRun keys ∅ ops ∧
    (dyadicSFM.runSequence hk keys ops).cost ≤
      80 * k * (1 + Nat.clog 2 k) + 18 * SFMOp.numDecreases ops + 3 * SFMOp.numQueries ops := by
  have h := dyadicSFM.runSequence_spec hk keys ops hv
  refine ⟨h.1, ?_⟩
  have hcost := h.2
  rw [SFMFamily.initSplitBudget, dyadicSFM_budgetPerElem, dyadicSFM_decCost, dyadicSFM_findCost] at hcost
  linarith

/-- Helper: `sfmBlockSize k ≤ L k` for `k ≥ 1`. -/
private theorem sfmBlockSize_le_L {k : ℕ} (hk : 1 ≤ k) : sfmBlockSize k ≤ L k := by
  unfold sfmBlockSize
  apply max_le (L_ge_two k hk)
  unfold L
  exact Nat.clog_mono_right 2 (by omega)

/-- Helper: `Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) ≤ Nat.clog 2 (Nat.clog 2 (L k + 2) + 2)` for `k ≥ 1`. -/
private theorem clog_double_block_le {k : ℕ} (hk : 1 ≤ k) :
    Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) ≤ Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) := by
  apply Nat.clog_mono_right 2
  have h1 : sfmBlockSize k ≤ L k := sfmBlockSize_le_L hk
  have h2 : Nat.clog 2 (sfmBlockSize k + 1) ≤ Nat.clog 2 (L k + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have heq : sfmBlockSize (sfmBlockSize k) = max 2 (Nat.clog 2 (sfmBlockSize k + 1)) := rfl
  rw [heq]
  exact max_le (by omega) (by omega)

private theorem blockedSFM_decCost (L : SFMFamily) :
    (blockedSFM L).decCost = 25 + L.decCost + dyadicSFM.decCost + L.descCost + dyadicSFM.descCost := rfl
private theorem blockedSFM_findCost (L : SFMFamily) :
    (blockedSFM L).findCost = 4 + max L.descCost dyadicSFM.descCost := rfl
private theorem blockedSFM_descCost (L : SFMFamily) :
    (blockedSFM L).descCost = 3 + max L.descCost dyadicSFM.descCost := rfl
private theorem blockedSFM_budgetPerElem (L : SFMFamily) (k : ℕ) :
    (blockedSFM L).budgetPerElem k =
      (400 + L.findCost + blockedSplitOverhead L) + L.budgetPerElem (sfmBlockSize k) := rfl

private theorem splitFindminSFM_decCost_le : splitFindminSFM.decCost ≤ 5000 := by
  simp only [splitFindminSFM, blocked1SFM, blockedSFM_decCost, blockedSFM_descCost,
    dyadicSFM_decCost, dyadicSFM_descCost]
  omega

private theorem splitFindminSFM_findCost_le : splitFindminSFM.findCost ≤ 5000 := by
  simp only [splitFindminSFM, blocked1SFM, blockedSFM_findCost, blockedSFM_descCost, dyadicSFM_descCost]
  omega

private theorem splitFindminSFM_const_le :
    (400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
    (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80 ≤ 4000 := by
  simp only [blocked1SFM, blockedSplitOverhead, blockedSFM_findCost, blockedSFM_descCost,
    dyadicSFM_findCost, dyadicSFM_descCost]
  omega

private theorem splitFindminSFM_budget_eq (k : ℕ) :
    splitFindminSFM.budgetPerElem k =
      ((400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
       (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80) +
      80 * Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) := by
  simp only [splitFindminSFM, blocked1SFM, blockedSFM_budgetPerElem, dyadicSFM_budgetPerElem]
  ring

/-- **Lemma 3.11 (`lem:sequences`)**: Two-level blocking achieves exact
correctness, worst-case `O(1)` decrease/query/descriptor lookup, and total cost
`O(q + q' + k τ(k))` across initialization, arbitrary valid splits, `q` decreases,
and `q'` queries. -/
theorem splitFindmin_spec {k : ℕ} (hk : 1 ≤ k)
    (keys : Fin k → WithTop ℝ) (ops : List (SFMOp k)) (hv : ValidOps ∅ ops) :
    (splitFindminSFM.runSequence hk keys ops).val = specRun keys ∅ ops ∧
    ((splitFindminSFM.runSequence hk keys ops).cost : ℝ) ≤
      5000 * ((SFMOp.numDecreases ops : ℝ) + (SFMOp.numQueries ops : ℝ) + (k : ℝ) * tau k) := by
  have h := splitFindminSFM.runSequence_spec hk keys ops hv
  refine ⟨h.1, ?_⟩
  have hcostR : ((splitFindminSFM.runSequence hk keys ops).cost : ℝ) ≤
      (splitFindminSFM.initSplitBudget k : ℝ) +
      (SFMOp.numDecreases ops : ℝ) * (splitFindminSFM.decCost : ℝ) +
      (SFMOp.numQueries ops : ℝ) * (splitFindminSFM.findCost : ℝ) := by
    exact_mod_cast h.2
  have hdec : (splitFindminSFM.decCost : ℝ) ≤ 5000 := by exact_mod_cast splitFindminSFM_decCost_le
  have hfind : (splitFindminSFM.findCost : ℝ) ≤ 5000 := by exact_mod_cast splitFindminSFM_findCost_le
  have hclog_tau : (Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) : ℝ) ≤ 10 * tau k := by
    have h1 : (Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) : ℝ) ≤
        (Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) : ℝ) := by
      exact_mod_cast clog_double_block_le hk
    exact le_trans h1 (clog_clog_L_le_tau k)
  have htau2 : (2 : ℝ) ≤ tau k := tau_ge_two k
  have hconst : (((400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
      (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80 : ℕ) : ℝ) ≤ 4000 := by
    exact_mod_cast splitFindminSFM_const_le
  have hbud_per : (splitFindminSFM.budgetPerElem k : ℝ) ≤ 5000 * tau k := by
    rw [splitFindminSFM_budget_eq]
    push_cast at hconst ⊢
    linarith
  have hinit_le : (splitFindminSFM.initSplitBudget k : ℝ) ≤ 5000 * ((k : ℝ) * tau k) := by
    rw [SFMFamily.initSplitBudget]
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hq_nn : (0 : ℝ) ≤ (SFMOp.numDecreases ops : ℝ) := Nat.cast_nonneg _
  have hq'_nn : (0 : ℝ) ≤ (SFMOp.numQueries ops : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Interval bounds from the paper decomposition, exposed for the stored
node/cache correctness proofs. This is an erased mathematical facade. -/
theorem dyadicDecompFrom_interval_bounds (height idx lower upper : ℕ) (node : DyadicNode)
    (member : node∈dyadicDecompFrom height idx lower upper) :
    lower ≤ node.lo ∧ node.lo < node.hi ∧ node.hi ≤ upper := by
  have bounds := dyadicDecompFrom_bounds height idx lower upper node member
  exact ⟨bounds.1,bounds.2.1,bounds.2.2.1⟩

end SSSP.Primitives
