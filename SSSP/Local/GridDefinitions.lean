import SSSP.Model.CostModel
import SSSP.Primitives.SearchSelect
import Mathlib.Tactic

/-! Generic doubling-grid definitions and their mathematical specification. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

structure DoublingGrid where
  len : ℕ
  base : Fin len → ℝ
  base_pos : ∀ k, 0 < base k
  disjoint_step : ∀ (k : Fin len) (hk : k.val + 1 < len), 2 * base k ≤ base ⟨k.val + 1, hk⟩

namespace DoublingGrid

theorem base_strictMono (G : DoublingGrid) {i j : Fin G.len} (hij : i.val < j.val) :
    2 * G.base i ≤ G.base j := by
  have hgen : ∀ d (a : Fin G.len) (ha : a.val + d + 1 < G.len),
      2 * G.base a ≤ G.base ⟨a.val + d + 1, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact G.disjoint_step a ha
    | succ d ih =>
      intro a ha
      have ha1 : a.val + d + 1 < G.len := by omega
      have h1 := ih a ha1
      have h2 := G.disjoint_step ⟨a.val + d + 1, ha1⟩ (by dsimp only; omega)
      have heq : (⟨a.val + d + 1 + 1, by omega⟩ : Fin G.len) = ⟨a.val + (d + 1) + 1, ha⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq] at h2
      have hpos := G.base_pos ⟨a.val + d + 1, ha1⟩
      linarith
  have hres := hgen (j.val - i.val - 1) i (by omega)
  have heq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin G.len) = j :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at hres

theorem class_mono (G : DoublingGrid) {i j : Fin G.len} {x y : ℝ}
    (hx1 : G.base i ≤ x) (_hx2 : x < 2 * G.base i)
    (_hy1 : G.base j ≤ y) (hy2 : y < 2 * G.base j) (hxy : x ≤ y) :
    i.val ≤ j.val := by
  by_contra hgt; push Not at hgt
  have hstep := G.base_strictMono hgt
  linarith

theorem class_unique (G : DoublingGrid) {i j : Fin G.len} {x : ℝ}
    (hi1 : G.base i ≤ x) (hi2 : x < 2 * G.base i)
    (hj1 : G.base j ≤ x) (hj2 : x < 2 * G.base j) : i = j := by
  have h1 := G.class_mono hi1 hi2 hj1 hj2 (le_refl x)
  have h2 := G.class_mono hj1 hj2 hi1 hi2 (le_refl x)
  exact Fin.ext (by omega)

end DoublingGrid

/-- Merge left-endpoint-sorted positive intervals whenever `next.1 ≤ 2 * cur.2`. -/
noncomputable def mergeIntervalsAux : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p :: q :: rest =>
    by
      classical
      exact if q.1 ≤ 2 * p.2 then mergeIntervalsAux ((p.1, max p.2 q.2) :: rest)
      else p :: mergeIntervalsAux (q :: rest)
termination_by l => l.length

theorem mergeIntervalsAux_spec (l : List (ℝ × ℝ))
    (hp : ∀ p ∈ l, 0 < p.1 ∧ p.1 ≤ p.2) (hpw : l.Pairwise (fun p q => p.1 ≤ q.1)) :
    (∀ c ∈ mergeIntervalsAux l, 0 < c.1 ∧ c.1 ≤ c.2) ∧
    (mergeIntervalsAux l).Pairwise (fun c1 c2 => 2 * c1.2 < c2.1) ∧
    (∀ p ∈ l, ∃ c ∈ mergeIntervalsAux l, c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∧
    (∀ a : ℝ, (∀ p ∈ l, a < p.1) → ∀ c ∈ mergeIntervalsAux l, a < c.1) := by
  classical
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [mergeIntervalsAux]
    | cons p tail =>
      cases tail with
      | nil =>
        simp only [mergeIntervalsAux]
        refine ⟨hp, List.pairwise_singleton _ _, fun x hx => ?_, fun a ha c hc => ha c hc⟩
        simp only [List.mem_singleton] at hx ⊢
        subst hx; exact ⟨x, rfl, le_refl _, le_refl _⟩
      | cons q rest =>
        have hp_pos := hp p List.mem_cons_self
        have hpq_le : p.1 ≤ q.1 := (List.pairwise_cons.mp hpw).1 q List.mem_cons_self
        unfold mergeIntervalsAux
        split_ifs with hov
        · let l' := (p.1, max p.2 q.2) :: rest
          have hlen' : l'.length < n := by simp [l', ← hn]
          have hp' : ∀ r ∈ l', 0 < r.1 ∧ r.1 ≤ r.2 := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hp_pos.1, hp_pos.2.trans (le_max_left _ _)⟩
            · exact hp r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))
          have hpw' : l'.Pairwise (fun a b => a.1 ≤ b.1) := by
            rw [List.pairwise_cons] at hpw ⊢
            refine ⟨fun r hr => hpw.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hpw.2).2⟩
          obtain ⟨h1, h2, h3, h4⟩ := ih l'.length hlen' l' hp' hpw' rfl
          refine ⟨h1, h2, fun r hr => ?_, fun a ha => h4 a fun r hr => ?_⟩
          · rcases List.mem_cons.mp hr with heq | hr1
            · rw [heq]
              obtain ⟨c, hc, hc1, hc2⟩ := h3 (p.1, max p.2 q.2) List.mem_cons_self
              exact ⟨c, hc, hc1, (le_max_left _ _).trans hc2⟩
            · rcases List.mem_cons.mp hr1 with heq | hr2
              · rw [heq]
                obtain ⟨c, hc, hc1, hc2⟩ := h3 (p.1, max p.2 q.2) List.mem_cons_self
                exact ⟨c, hc, hc1.trans hpq_le, (le_max_right _ _).trans hc2⟩
              · exact h3 r (List.mem_cons_of_mem _ hr2)
          · rcases List.mem_cons.mp hr with heq | hr'
            · rw [heq]; exact ha p List.mem_cons_self
            · exact ha r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))
        · push Not at hov
          let l' := q :: rest
          have hlen' : l'.length < n := by simp [l', ← hn]
          have hp' : ∀ r ∈ l', 0 < r.1 ∧ r.1 ≤ r.2 := fun r hr => hp r (List.mem_cons_of_mem _ hr)
          have hpw' : l'.Pairwise (fun a b => a.1 ≤ b.1) := (List.pairwise_cons.mp hpw).2
          obtain ⟨h1, h2, h3, h4⟩ := ih l'.length hlen' l' hp' hpw' rfl
          have hall_gt : ∀ r ∈ l', 2 * p.2 < r.1 := by
            intro r hr
            rcases List.mem_cons.mp hr with heq | hr'
            · rw [heq]; exact hov
            · exact lt_of_lt_of_le hov ((List.pairwise_cons.mp hpw').1 r hr')
          refine ⟨fun r hr => ?_, ?_, fun r hr => ?_, fun a ha c hc => ?_⟩
          · rcases List.mem_cons.mp hr with heq | hr'; rw [heq]; exact hp_pos; exact h1 r hr'
          · exact List.pairwise_cons.mpr ⟨h4 (2 * p.2) hall_gt, h2⟩
          · rcases List.mem_cons.mp hr with heq | hr'
            · rw [heq]; exact ⟨p, List.mem_cons_self, le_refl _, le_refl _⟩
            · obtain ⟨c, hc, hc1, hc2⟩ := h3 r hr'
              exact ⟨c, List.mem_cons_of_mem _ hc, hc1, hc2⟩
          · rcases List.mem_cons.mp hc with heq | hc'
            · rw [heq]; exact ha p List.mem_cons_self
            · exact h4 a (fun r hr => ha r (List.mem_cons_of_mem _ hr)) c hc'

noncomputable def compDoublingPts (c : ℝ × ℝ) : List ℝ := by
  classical
  exact if hc1 : 0 < c.1 then
    let hex : ∃ k : ℕ, c.2 < c.1 * (2 : ℝ) ^ k := by
      obtain ⟨n, hn⟩ := exists_nat_gt (c.2 / c.1)
      refine ⟨n, ?_⟩
      have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      rw [mul_comm]; exact (div_lt_iff₀ hc1).mp (lt_trans hn hpow)
    (List.range (Nat.find hex)).map fun j => c.1 * (2 : ℝ) ^ j
  else []

theorem compDoublingPts_spec (c : ℝ × ℝ) (hc1 : 0 < c.1) (hc12 : c.1 ≤ c.2) :
    (∀ g ∈ compDoublingPts c, 0 < g ∧ c.1 ≤ g ∧ g ≤ c.2) ∧
    (compDoublingPts c).Pairwise (fun a b => 2 * a ≤ b) ∧
    (∀ x : ℝ, c.1 ≤ x → x ≤ c.2 → ∃ g ∈ compDoublingPts c, g ≤ x ∧ x < 2 * g) := by
  classical
  unfold compDoublingPts
  rw [dif_pos hc1]
  let hex : ∃ k : ℕ, c.2 < c.1 * (2 : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := exists_nat_gt (c.2 / c.1)
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    rw [mul_comm]; exact (div_lt_iff₀ hc1).mp (lt_trans hn hpow)
  set d := Nat.find hex
  have hd_spec : c.2 < c.1 * (2 : ℝ) ^ d := Nat.find_spec hex
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hj
    have hj_le : c.1 * (2 : ℝ) ^ j ≤ c.2 := by
      have hnot := Nat.find_min hex hj; linarith
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    exact ⟨mul_pos hc1 (by positivity), by nlinarith, hj_le⟩
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i j} hij => ?_
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * (c.1 * (2 : ℝ) ^ i) = c.1 * (2 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
      _ ≤ c.1 * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hpow (le_of_lt hc1)
  · intro x hx1 hx2
    have hex_x : ∃ k : ℕ, x < c.1 * (2 : ℝ) ^ k := ⟨d, lt_of_le_of_lt hx2 hd_spec⟩
    set k := Nat.find hex_x
    have hk_spec : x < c.1 * (2 : ℝ) ^ k := Nat.find_spec hex_x
    have hk_pos : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, mul_one] at hk_spec; linarith
    have hk_le_d : k ≤ d := Nat.find_min' hex_x (lt_of_le_of_lt hx2 hd_spec)
    have hprev : c.1 * (2 : ℝ) ^ (k - 1) ≤ x := by
      have hnot := Nat.find_min hex_x (by omega : k - 1 < k); linarith
    refine ⟨c.1 * (2 : ℝ) ^ (k - 1), List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩,
      hprev, ?_⟩
    have h2k : 2 * (c.1 * (2 : ℝ) ^ (k - 1)) = c.1 * (2 : ℝ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    linarith

noncomputable def buildMergedDoublingGrid (intervals : List (ℝ × ℝ))
    (hpos : ∀ p ∈ intervals, 0 < p.1 ∧ p.1 ≤ p.2) :
    { grid : DoublingGrid //
      (∀ p ∈ intervals, ∀ x : ℝ, p.1 ≤ x → x ≤ p.2 →
        ∃ k : Fin grid.len, grid.base k ≤ x ∧ x < 2 * grid.base k) } := by
  classical
  let sorted := intervals.mergeSort (fun p q => decide (p.1 ≤ q.1))
  have hperm : sorted.Perm intervals := List.mergeSort_perm intervals _
  have hpos_s : ∀ p ∈ sorted, 0 < p.1 ∧ p.1 ≤ p.2 := fun p hp => hpos p (hperm.mem_iff.mp hp)
  have hpair_s : sorted.Pairwise (fun p q => p.1 ≤ q.1) := by
    have hpw := List.pairwise_mergeSort (le := fun p q : ℝ × ℝ => decide (p.1 ≤ q.1))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b => by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact le_total a.1 b.1)
      intervals
    exact hpw.imp (by intro a b h; exact of_decide_eq_true h)
  obtain ⟨hc_pos, hc_gap, hc_cov, _⟩ := mergeIntervalsAux_spec sorted hpos_s hpair_s
  let merged := mergeIntervalsAux sorted
  let allPts : List ℝ := merged.flatMap compDoublingPts
  have hall_pos : ∀ g ∈ allPts, 0 < g := by
    intro g hg
    obtain ⟨c, hc, hg'⟩ := List.mem_flatMap.mp hg
    exact ((compDoublingPts_spec c (hc_pos c hc).1 (hc_pos c hc).2).1 g hg').1
  have hall_pw : allPts.Pairwise (fun a b => 2 * a ≤ b) := by
    have hflat : ∀ (l : List (ℝ × ℝ)),
        (∀ c ∈ l, 0 < c.1 ∧ c.1 ≤ c.2) →
        l.Pairwise (fun c1 c2 => 2 * c1.2 < c2.1) →
        (l.flatMap compDoublingPts).Pairwise (fun a b => 2 * a ≤ b) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons c rest ih =>
        intro hlp hpw
        rw [List.flatMap_cons, List.pairwise_append]
        have hcp := compDoublingPts_spec c (hlp c List.mem_cons_self).1 (hlp c List.mem_cons_self).2
        refine ⟨hcp.2.1, ih (fun r hr => hlp r (List.mem_cons_of_mem _ hr)) (List.pairwise_cons.mp hpw).2,
          fun a ha b hb => ?_⟩
        obtain ⟨r, hr, hb'⟩ := List.mem_flatMap.mp hb
        have hgap := (List.pairwise_cons.mp hpw).1 r hr
        have ha_le := (hcp.1 a ha).2.2
        have hb_ge := ((compDoublingPts_spec r (hlp r (List.mem_cons_of_mem _ hr)).1
          (hlp r (List.mem_cons_of_mem _ hr)).2).1 b hb').2.1
        linarith
    exact hflat merged hc_pos hc_gap
  let grid : DoublingGrid :=
    { len := allPts.length
      base := fun k => allPts[k]
      base_pos := fun k => hall_pos _ (List.getElem_mem k.isLt)
      disjoint_step := fun k hk => List.pairwise_iff_getElem.mp hall_pw k.val (k.val + 1) k.isLt hk (by omega) }
  refine ⟨grid, fun p hp x hx1 hx2 => ?_⟩
  obtain ⟨c, hc_mem, hc1, hc2⟩ := hc_cov p (hperm.mem_iff.mpr hp)
  have hcp := compDoublingPts_spec c (hc_pos c hc_mem).1 (hc_pos c hc_mem).2
  obtain ⟨g, hg_mem, hg1, hg2⟩ := hcp.2.2 x (hc1.trans hx1) (hx2.trans hc2)
  have hg_all : g ∈ allPts := List.mem_flatMap.mpr ⟨c, hc_mem, hg_mem⟩
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hg_all
  exact ⟨⟨idx, hidx⟩, by simpa [grid, heq] using hg1, by simpa [grid, heq] using hg2⟩

noncomputable def classifyInGrid (grid : DoublingGrid) (lo hi : ℕ) (x : ℝ) : Comp ℕ :=
  let span := hi - lo + 1
  let fuel := Nat.clog 2 (span + 1) + 1
  Comp.binarySearchAux
    (fun mid =>
      if h : mid < grid.len then Comp.bind (Comp.realAdd (grid.base ⟨mid, h⟩) (grid.base ⟨mid, h⟩)) fun upper => Comp.realLt x upper
      else Comp.pure true)
    fuel lo hi

theorem classifyInGrid_cost_le (grid : DoublingGrid) (lo hi : ℕ) (x : ℝ) :
    (classifyInGrid grid lo hi x).cost ≤ 13 * (Nat.clog 2 (hi - lo + 2) + 1)+2 := by
  unfold classifyInGrid
  dsimp only
  have h1 := Comp.binarySearchAux_cost_le
    (fun mid => if h : mid < grid.len then Comp.bind (Comp.realAdd (grid.base ⟨mid, h⟩) (grid.base ⟨mid, h⟩)) fun upper => Comp.realLt x upper else Comp.pure true)
    2
    (fun mid => by split_ifs <;> simp [Comp.bind_cost', Comp.realAdd_cost, Comp.realLt_cost])
    (Nat.clog 2 (hi - lo + 1 + 1) + 1) lo hi
  have heq : hi - lo + 1 + 1 = hi - lo + 2 := by omega
  rw [heq] at h1 ⊢
  omega


end SSSP.Local
