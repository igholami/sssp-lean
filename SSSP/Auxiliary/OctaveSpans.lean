import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Primitives.SearchSelect
import SSSP.Local.OwnerDecomposition
import SSSP.Routing.CriticalEdges
import SSSP.Auxiliary.OwnerCoordinate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Octave Spans and Overlapping Ranges (Section 7.3: Lemma 7.3 / `lem:span`)

Formalizes the first part of Section 7.3 of the SSSP paper:
1. Analytic, combinatorial, and geometric-series helpers.
2. **Tree pieces `P` and graph pieces `C`** via the overlapping range test
   `rangesOverlap u v ↔ r_v ≤ 16 R_u ∧ r_u ≤ 16 R_v ↔ [r_u/4, 4 R_u] ∩ [r_v/4, 4 R_v] ≠ ∅`.
3. **Lemma 7.3 (`lem:span`) — Octave spans of overlapping ranges**:
   - Tree-piece root bound `R_x ≤ (17 / 16) * r_x`.
   - Included tree-edge growth bound `R_v ≤ 17 * R_u`.
   - Total dyadic grid points across all graph pieces `C` (7 octaves below `min_C r` to ≥ 2 octaves
     above `max_C R`) is `≤ 21 * N = O(N)`.
   - Assignment of dyadic width `q_v` (`32 q_v ≤ r_v < 64 q_v`) and upper marker `U_v^+`
     (`R_v < U_v^+ ≤ 2 R_v`), plus neighbor jump bound `O(log(b + 4))` enabling
     `O(1 + log log(b + 4))` finger binary search per vertex.
-/

set_option autoImplicit false

namespace SSSP.Auxiliary

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

/-! ## Section 0: Analytic, Combinatorial, and Geometric-Series Helpers -/

section AnalyticHelpers

theorem pow_two_le_of_le_logb {m : ℕ} {x : ℝ} (hx : 0 < x)
    (h : (m : ℝ) ≤ Real.logb 2 x) : (2 : ℝ) ^ m ≤ x := by
  by_contra hlt
  push Not at hlt
  have hlog : Real.logb 2 x < Real.logb 2 ((2 : ℝ) ^ m) :=
    Real.logb_lt_logb (by norm_num) hx hlt
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

theorem lt_pow_two_of_logb_lt {m : ℕ} {x : ℝ} (_hx : 0 < x)
    (h : Real.logb 2 x < (m : ℝ)) : x < (2 : ℝ) ^ m := by
  by_contra hge
  push Not at hge
  have hlog : Real.logb 2 ((2 : ℝ) ^ m) ≤ Real.logb 2 x :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hge
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

theorem sum_half_pow_eq (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem sum_half_pow_le_two (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  rw [sum_half_pow_eq]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Finite geometric series bound for dyadic scales strictly above threshold `B > 0`:
`∑_{k ∈ S} 1 / (2^k * g₀) ≤ 2 / B`. -/
theorem sum_inv_pow_two_ge_threshold {S : Finset ℕ} {g₀ B : ℝ}
    (hg₀ : 0 < g₀) (hB : 0 < B)
    (hgt : ∀ k ∈ S, B < (2 : ℝ) ^ k * g₀) :
    (∑ k ∈ S, 1 / ((2 : ℝ) ^ k * g₀)) ≤ 2 / B := by
  by_cases hne : S.Nonempty
  · set k₀ := S.min' hne
    set M := S.max' hne
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hne
    have hk₀_gt : B < (2 : ℝ) ^ k₀ * g₀ := hgt k₀ hk₀_mem
    have hpow_pos : 0 < (2 : ℝ) ^ k₀ * g₀ := by positivity
    have hterm : ∀ k ∈ S, 1 / ((2 : ℝ) ^ k * g₀) =
        (1 / ((2 : ℝ) ^ k₀ * g₀)) * (1 / 2 : ℝ) ^ (k - k₀) := by
      intro k hk
      have hle : k₀ ≤ k := Finset.min'_le S k hk
      have hk_eq : k = k₀ + (k - k₀) := (Nat.add_sub_cancel' hle).symm
      conv_lhs => rw [hk_eq, pow_add]
      have h2ne : (2 : ℝ) ^ (k - k₀) ≠ 0 := by positivity
      have h1ne : (2 : ℝ) ^ k₀ ≠ 0 := by positivity
      have hgne : g₀ ≠ 0 := ne_of_gt hg₀
      rw [one_div_pow]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hinj : Set.InjOn (fun k => k - k₀) (S : Set ℕ) := by
      intro a ha b hb hab
      have ha' : k₀ ≤ a := Finset.min'_le S a ha
      have hb' : k₀ ≤ b := Finset.min'_le S b hb
      dsimp only at hab
      omega
    have hsub : S.image (fun k => k - k₀) ⊆ Finset.range (M - k₀ + 1) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hkM : k ≤ M := Finset.le_max' S k hk
      rw [Finset.mem_range]; omega
    have hsum_le : (∑ k ∈ S, (1 / 2 : ℝ) ^ (k - k₀)) ≤ 2 := by
      calc (∑ k ∈ S, (1 / 2 : ℝ) ^ (k - k₀))
          = ∑ j ∈ S.image (fun k => k - k₀), (1 / 2 : ℝ) ^ j :=
            (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ j ∈ Finset.range (M - k₀ + 1), (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 2 := sum_half_pow_le_two _
    have hinv_le : 1 / ((2 : ℝ) ^ k₀ * g₀) ≤ 1 / B :=
      one_div_le_one_div_of_le hB (le_of_lt hk₀_gt)
    calc (1 / ((2 : ℝ) ^ k₀ * g₀)) * (∑ k ∈ S, (1 / 2 : ℝ) ^ (k - k₀))
        ≤ (1 / ((2 : ℝ) ^ k₀ * g₀)) * 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / B) * 2 := mul_le_mul_of_nonneg_right hinv_le (by norm_num)
      _ = 2 / B := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

/-- A list-encoded path in `S` along adjacency `adj`. -/
inductive AdjChain {α : Type*} (S : Finset α) (adj : α → α → Prop) : α → α → List α → Prop
  | single {x : α} (hx : x ∈ S) : AdjChain S adj x x [x]
  | cons {x y z : α} {rest : List α} (hx : x ∈ S) (hxy : adj x y)
      (hrest : AdjChain S adj y z rest) : AdjChain S adj x z (x :: rest)

private theorem adjChain_head_mem {α : Type*} {S : Finset α} {adj : α → α → Prop}
    {x y : α} {l : List α} (hc : AdjChain S adj x y l) : x ∈ S := by
  cases hc <;> assumption

private theorem adjChain_mem_S {α : Type*} {S : Finset α} {adj : α → α → Prop}
    {x y : α} {l : List α} (hc : AdjChain S adj x y l) : ∀ z ∈ l, z ∈ S := by
  induction hc with
  | single hx => intro z hz; simp only [List.mem_singleton] at hz; exact hz ▸ hx
  | cons hx _ _ ih =>
    intro z hz; simp only [List.mem_cons] at hz
    rcases hz with rfl | hz; exact hx; exact ih z hz

private theorem adjChain_suffixFrom {α : Type*} {S : Finset α} {adj : α → α → Prop}
    {x y : α} {l : List α} (hc : AdjChain S adj x y l) (hnd : l.Nodup)
    {w : α} (hw : w ∈ l) : ∃ l', l'.Nodup ∧ AdjChain S adj w y l' := by
  induction hc with
  | single hx =>
    simp only [List.mem_singleton] at hw; subst hw
    exact ⟨[w], List.nodup_singleton w, .single hx⟩
  | @cons a b c rest ha hab hrest ih =>
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hwr
    · exact ⟨w :: rest, hnd, .cons ha hab hrest⟩
    · exact ih (List.nodup_cons.mp hnd).2 hwr

private theorem adjChain_to_nodup {α : Type*} {S : Finset α} {adj : α → α → Prop}
    {x y : α} {l : List α} (hc : AdjChain S adj x y l) :
    ∃ l', l'.Nodup ∧ AdjChain S adj x y l' := by
  induction hc with
  | single hx => exact ⟨[_], List.nodup_singleton _, .single hx⟩
  | @cons a b c rest ha hab _ ih =>
    obtain ⟨l', hnd', hc'⟩ := ih
    by_cases ham : a ∈ l'
    · exact adjChain_suffixFrom hc' hnd' ham
    · exact ⟨a :: l', List.nodup_cons.mpr ⟨ham, hnd'⟩, .cons ha hab hc'⟩

private theorem adjChain_of_reflTransGen {α : Type*} {S : Finset α} {adj : α → α → Prop}
    {x y : α} (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) x y) :
    ∃ l, AdjChain S adj x y l := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[y], .single hx⟩
  | head hstep _ ih =>
    obtain ⟨hu, hv, huv⟩ := hstep
    obtain ⟨l, hl⟩ := ih hv
    exact ⟨_ :: l, .cons hu huv hl⟩

private theorem adjChain_bound {α : Type*} [DecidableEq α] {S : Finset α} {a b : α → ℝ}
    {adj : α → α → Prop}
    (hadj : ∀ u ∈ S, ∀ v ∈ S, adj u v → a v ≤ b u)
    {x y : α} {l : List α} (hc : AdjChain S adj x y l) (hnd : l.Nodup) :
    b y - a x ≤ ∑ z ∈ l.toFinset, (b z - a z) := by
  induction hc with
  | single _ => simp
  | @cons u v z rest hu huv hrest ih =>
    obtain ⟨hu_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hvS : v ∈ S := adjChain_head_mem hrest
    have hih := ih hrest_nd
    have hstep : a v ≤ b u := hadj u hu v hvS huv
    have hu_not_fs : u ∉ rest.toFinset := by simpa using hu_not
    rw [List.toFinset_cons, Finset.sum_insert hu_not_fs]
    linarith

/-- **Connected Overlapping Intervals Bound**: If every element `x ∈ S` carries an interval
`[a x, b x]` and `x₀` reaches `y₀` inside `S` through steps with `a v ≤ b u`, then
`b y₀ - a x₀ ≤ ∑ x ∈ S, (b x - a x)`. -/
theorem connected_overlapping_intervals {α : Type*} [DecidableEq α]
    (S : Finset α) (a b : α → ℝ) (adj : α → α → Prop)
    (hle : ∀ x ∈ S, a x ≤ b x)
    (hadj : ∀ u ∈ S, ∀ v ∈ S, adj u v → a v ≤ b u)
    {x₀ y₀ : α} (hx₀ : x₀ ∈ S)
    (hconn : Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) x₀ y₀) :
    b y₀ - a x₀ ≤ ∑ x ∈ S, (b x - a x) := by
  obtain ⟨l₀, hl₀⟩ := adjChain_of_reflTransGen hx₀ hconn
  obtain ⟨l, hnd, hl⟩ := adjChain_to_nodup hl₀
  have h1 := adjChain_bound hadj hl hnd
  have hsub : l.toFinset ⊆ S := fun z hz => adjChain_mem_S hl z (List.mem_toFinset.mp hz)
  have h2 : (∑ z ∈ l.toFinset, (b z - a z)) ≤ ∑ z ∈ S, (b z - a z) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => sub_nonneg.mpr (hle z hz))
  exact h1.trans h2

/-- Doubly-logarithmic bound: for every `b ≥ 1`,
`1 + ⌈log₂(⌈log₂(16(b+1)+2)⌉ + 8)⌉ ≤ 6 * (1 + log₂ log₂(b + 4))`. -/
theorem clog_clog_le_logb_logb (b : ℕ) (hb : 1 ≤ b) :
    ((1 + Nat.clog 2 (Nat.clog 2 (16 * (b + 1) + 2) + 8) : ℕ) : ℝ) ≤
      6 * (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4))) := by
  set y : ℝ := Real.logb 2 ((b : ℝ) + 4)
  have hb4_ge : (4 : ℝ) < (b : ℝ) + 4 := by
    have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hy_ge2 : (2 : ℝ) ≤ y := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 ((b : ℝ) + 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num])
  have hlogy_ge1 : (1 : ℝ) ≤ Real.logb 2 y := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 y := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hy_ge2
  have hc1 : (Nat.clog 2 (16 * (b + 1) + 2) : ℝ) ≤ y + 6 := by
    have h1 := clog_le_logb_two_add_one (16 * (b + 1) + 2) (by omega)
    have hle : ((16 * (b + 1) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) * ((b : ℝ) + 4) := by
      push_cast; linarith
    have h2 : Real.logb 2 ((16 * (b + 1) + 2 : ℕ) : ℝ) ≤ 5 + y := by
      calc Real.logb 2 ((16 * (b + 1) + 2 : ℕ) : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (5 : ℕ) * ((b : ℝ) + 4)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        _ = Real.logb 2 ((2 : ℝ) ^ (5 : ℕ)) + y :=
            Real.logb_mul (by positivity) (by positivity)
        _ = 5 + y := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    linarith
  have hc2 : (Nat.clog 2 (Nat.clog 2 (16 * (b + 1) + 2) + 8) : ℝ) ≤ 4 + Real.logb 2 y := by
    have h1 := clog_le_logb_two_add_one (Nat.clog 2 (16 * (b + 1) + 2) + 8) (by omega)
    have hle : ((Nat.clog 2 (16 * (b + 1) + 2) + 8 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) * y := by
      push_cast; linarith
    have h2 : Real.logb 2 ((Nat.clog 2 (16 * (b + 1) + 2) + 8 : ℕ) : ℝ) ≤ 3 + Real.logb 2 y := by
      calc Real.logb 2 ((Nat.clog 2 (16 * (b + 1) + 2) + 8 : ℕ) : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ) * y) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        _ = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) + Real.logb 2 y :=
            Real.logb_mul (by positivity) (by linarith)
        _ = 3 + Real.logb 2 y := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    linarith
  push_cast
  linarith

end AnalyticHelpers

/-! ## Section 1: Auxiliary Root Quantities, Overlapping Ranges, Tree Pieces, and Graph Pieces -/

section Pieces

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Common root vertex `a` typed as a vertex of `auxGraph D cert`. -/
noncomputable def auxRoot : Fin (auxGraph D cert).n := rootA D

/-- Root tree distance `R_x = D_{T'}(x, rootA)` in `auxMST D cert`. -/
noncomputable def auxR (x : Fin (auxGraph D cert).n) : ℝ :=
  D_T (auxMST D cert) x (auxRoot D cert)

/-- Root tree bottleneck `r_x = b_{T'}(x, rootA)` in `auxMST D cert`. -/
noncomputable def auxr (x : Fin (auxGraph D cert).n) : ℝ :=
  b_T (auxMST D cert) x (auxRoot D cert)

theorem auxR_auxProj (v : Fin G.n) : auxR D cert (auxProj D v) = D.R v :=
  auxMST_D_T_root D cert v

theorem auxr_auxProj (v : Fin G.n) : auxr D cert (auxProj D v) = D.r v :=
  auxMST_b_T_root D cert v

theorem auxR_root : auxR D cert (auxRoot D cert) = 0 := D_T_self _ _

theorem auxr_root : auxr D cert (auxRoot D cert) = 0 := b_T_self _ _

theorem auxr_nonneg (x : Fin (auxGraph D cert).n) : 0 ≤ auxr D cert x := b_T_nonneg _ _ _

theorem auxR_nonneg (x : Fin (auxGraph D cert).n) : 0 ≤ auxR D cert x := D_T_nonneg _ _ _

theorem auxr_le_auxR (x : Fin (auxGraph D cert).n) : auxr D cert x ≤ auxR D cert x :=
  b_T_le_D_T _ _ _

theorem auxR_le_h_mul_auxr (x : Fin (auxGraph D cert).n) :
    auxR D cert x ≤ (D.h : ℝ) * auxr D cert x := by
  obtain ⟨v, hv⟩ := auxProj_surj D x
  have hv' : (auxProj D v : Fin (auxGraph D cert).n) = x := hv
  rw [← hv', auxR_auxProj, auxr_auxProj]
  exact D.R_le_h_mul_r v

theorem auxr_eq_zero_iff (x : Fin (auxGraph D cert).n) :
    auxr D cert x = 0 ↔ x = auxRoot D cert := by
  obtain ⟨v, hv⟩ := auxProj_surj D x
  have hv' : (auxProj D v : Fin (auxGraph D cert).n) = x := hv
  rw [← hv', auxr_auxProj, D.r_eq_zero_iff]
  exact (auxProj_eq_rootA_iff D v).symm

theorem auxr_pos_of_ne_root {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert) :
    0 < auxr D cert x := by
  rcases lt_or_eq_of_le (auxr_nonneg D cert x) with h | h
  · exact h
  · exact absurd ((auxr_eq_zero_iff D cert x).mp h.symm) hx

theorem auxR_pos_of_ne_root {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert) :
    0 < auxR D cert x :=
  lt_of_lt_of_le (auxr_pos_of_ne_root D cert hx) (auxr_le_auxR D cert x)

/-- Rooted owner-spoke MST `T'` rooted at `auxRoot D cert`. -/
noncomputable def auxRooted : RootedTree (auxGraph D cert).n :=
  rootedOfTree (auxMST D cert) (auxRoot D cert)

theorem auxRooted_parent_eq {x p : Fin (auxGraph D cert).n}
    (hp : (auxRooted D cert).parent x = some p) :
    ∃ e ∈ (auxMST D cert).edges,
      (auxGraph D cert).toMultigraph.EdgeStep x p e ∧
      auxR D cert x = (auxGraph D cert).w e + auxR D cert p ∧
      auxr D cert x = max ((auxGraph D cert).w e) (auxr D cert p) := by
  obtain ⟨e, heT, hstep, _, _, htp⟩ :=
    treeParent_some_spec (auxMST D cert) (auxRoot D cert) x p hp
  refine ⟨e, heT, hstep, ?_, ?_⟩
  · unfold auxR D_T; rw [htp]; rfl
  · unfold auxr b_T; rw [htp]; rfl

theorem auxr_le_of_parent {x p : Fin (auxGraph D cert).n}
    (hp : (auxRooted D cert).parent x = some p) :
    auxr D cert p ≤ auxr D cert x := by
  obtain ⟨_, _, _, _, hr⟩ := auxRooted_parent_eq D cert hp
  rw [hr]; exact le_max_right _ _

theorem auxR_lt_of_parent {x p : Fin (auxGraph D cert).n}
    (hp : (auxRooted D cert).parent x = some p) :
    auxR D cert p < auxR D cert x := by
  obtain ⟨e, _, _, hR, _⟩ := auxRooted_parent_eq D cert hp
  have hw := (auxGraph D cert).w_pos e
  linarith

theorem auxr_le_of_isAncestor {a v : Fin (auxGraph D cert).n}
    (hanc : (auxRooted D cert).IsAncestor a v) :
    auxr D cert a ≤ auxr D cert v := by
  have hgen : ∀ d (u w : Fin (auxGraph D cert).n),
      (auxRooted D cert).IsAncestor u w →
      (auxRooted D cert).depth w - (auxRooted D cert).depth u = d →
      auxr D cert u ≤ auxr D cert w := by
    intro d
    induction d with
    | zero =>
      intro u w huw hd
      have hdeq : (auxRooted D cert).depth u = (auxRooted D cert).depth w := by
        have := huw.1; omega
      have heq := (auxRooted D cert).isAncestor_of_eq_depth huw
        ((auxRooted D cert).isAncestor_refl w) hdeq
      rw [heq]
    | succ d ih =>
      intro u w huw hd
      have hne : u ≠ w := fun h => by subst h; omega
      cases hp : (auxRooted D cert).parent w with
      | none => have := (auxRooted D cert).depth_root w hp; have := huw.1; omega
      | some p =>
        have hup := (auxRooted D cert).isAncestor_of_parent_ne hp huw hne
        have hdp := (auxRooted D cert).depth_parent w p hp
        exact (ih u p hup (by have := hup.1; omega)).trans (auxr_le_of_parent D cert hp)
  exact hgen _ a v hanc rfl

/-- Overlapping range test on auxiliary vertices: `r_v ≤ 16 R_u ∧ r_u ≤ 16 R_v`. -/
def rangesOverlap (u v : Fin (auxGraph D cert).n) : Prop :=
  auxr D cert v ≤ 16 * auxR D cert u ∧ auxr D cert u ≤ 16 * auxR D cert v

theorem rangesOverlap_symm {u v : Fin (auxGraph D cert).n}
    (h : rangesOverlap D cert u v) : rangesOverlap D cert v u :=
  ⟨h.2, h.1⟩

theorem rangesOverlap_refl (u : Fin (auxGraph D cert).n) : rangesOverlap D cert u u := by
  have h1 := auxr_le_auxR D cert u
  have h2 := auxR_nonneg D cert u
  exact ⟨by linarith, by linarith⟩

/-- Equivalence of `rangesOverlap u v` with `[r_u / 4, 4 R_u] ∩ [r_v / 4, 4 R_v] ≠ ∅`. -/
theorem rangesOverlap_iff_Icc_nonempty (u v : Fin (auxGraph D cert).n) :
    rangesOverlap D cert u v ↔
      (Set.Icc (auxr D cert u / 4) (4 * auxR D cert u) ∩
       Set.Icc (auxr D cert v / 4) (4 * auxR D cert v)).Nonempty := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨max (auxr D cert u / 4) (auxr D cert v / 4), ⟨le_max_left _ _, ?_⟩,
      ⟨le_max_right _ _, ?_⟩⟩
    · apply max_le
      · linarith [auxr_le_auxR D cert u, auxR_nonneg D cert u]
      · linarith
    · apply max_le
      · linarith
      · linarith [auxr_le_auxR D cert v, auxR_nonneg D cert v]
  · rintro ⟨z, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨by linarith, by linarith⟩

/-- Tree-piece edges: non-root edges of `T'` whose endpoint ranges overlap. -/
def isTreePieceEdge (i : Fin (auxGraph D cert).m) : Prop :=
  i ∈ (auxMST D cert).edges ∧
  (auxGraph D cert).u i ≠ auxRoot D cert ∧
  (auxGraph D cert).v i ≠ auxRoot D cert ∧
  rangesOverlap D cert ((auxGraph D cert).u i) ((auxGraph D cert).v i)

noncomputable def treePieceEdgeSet : Finset (Fin (auxGraph D cert).m) :=
  Finset.univ.filter (fun i => isTreePieceEdge D cert i)

/-- Graph-piece edges: non-root edges of `auxGraph` whose endpoint ranges overlap. -/
def isGraphPieceEdge (i : Fin (auxGraph D cert).m) : Prop :=
  (auxGraph D cert).u i ≠ auxRoot D cert ∧
  (auxGraph D cert).v i ≠ auxRoot D cert ∧
  rangesOverlap D cert ((auxGraph D cert).u i) ((auxGraph D cert).v i)

noncomputable def graphPieceEdgeSet : Finset (Fin (auxGraph D cert).m) :=
  Finset.univ.filter (fun i => isGraphPieceEdge D cert i)

theorem treePieceEdgeSet_subset_auxMST :
    treePieceEdgeSet D cert ⊆ (auxMST D cert).edges := fun _ hi =>
  (Finset.mem_filter.mp hi).2.1

theorem treePieceEdgeSet_subset_graphPieceEdgeSet :
    treePieceEdgeSet D cert ⊆ graphPieceEdgeSet D cert := fun _ hi =>
  let h := (Finset.mem_filter.mp hi).2
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩

/-- Set of all non-root auxiliary vertices `V' \ {rootA}`. -/
noncomputable def nonRootVerts : Finset (Fin (auxGraph D cert).n) :=
  Finset.univ.erase (auxRoot D cert)

theorem mem_nonRootVerts_iff (x : Fin (auxGraph D cert).n) :
    x ∈ nonRootVerts D cert ↔ x ≠ auxRoot D cert := by
  simp [nonRootVerts]

theorem nonRootVerts_card_le : (nonRootVerts D cert).card ≤ G.n := by
  calc (nonRootVerts D cert).card
      ≤ (Finset.univ : Finset (Fin (auxGraph D cert).n)).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
    _ = auxN D := Fintype.card_fin _
    _ ≤ G.n := auxN_le_n D

/-- Tree piece `P` containing vertex `x`. -/
noncomputable def treePieceOf (x : Fin (auxGraph D cert).n) : Finset (Fin (auxGraph D cert).n) :=
  Finset.univ.filter fun y =>
    ReachableIn (auxGraph D cert).toMultigraph (treePieceEdgeSet D cert) x y

/-- Graph piece `C` containing vertex `x`. -/
noncomputable def graphPieceOf (x : Fin (auxGraph D cert).n) : Finset (Fin (auxGraph D cert).n) :=
  Finset.univ.filter fun y =>
    ReachableIn (auxGraph D cert).toMultigraph (graphPieceEdgeSet D cert) x y

theorem self_mem_treePieceOf (x : Fin (auxGraph D cert).n) : x ∈ treePieceOf D cert x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ x, reachableIn_refl _ x⟩

theorem self_mem_graphPieceOf (x : Fin (auxGraph D cert).n) : x ∈ graphPieceOf D cert x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ x, reachableIn_refl _ x⟩

theorem treePieceOf_nonempty (x : Fin (auxGraph D cert).n) : (treePieceOf D cert x).Nonempty :=
  ⟨x, self_mem_treePieceOf D cert x⟩

theorem graphPieceOf_nonempty (x : Fin (auxGraph D cert).n) : (graphPieceOf D cert x).Nonempty :=
  ⟨x, self_mem_graphPieceOf D cert x⟩

theorem treePieceOf_subset_graphPieceOf (x : Fin (auxGraph D cert).n) :
    treePieceOf D cert x ⊆ graphPieceOf D cert x := fun _ hy =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    reachableIn_mono (treePieceEdgeSet_subset_graphPieceEdgeSet D cert)
      (Finset.mem_filter.mp hy).2⟩

theorem treePieceOf_eq_of_mem {x y : Fin (auxGraph D cert).n}
    (hy : y ∈ treePieceOf D cert x) : treePieceOf D cert y = treePieceOf D cert x := by
  have hxy := (Finset.mem_filter.mp hy).2
  ext z; simp only [treePieceOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hyz => reachableIn_trans hxy hyz, fun hxz => reachableIn_trans (reachableIn_symm hxy) hxz⟩

theorem graphPieceOf_eq_of_mem {x y : Fin (auxGraph D cert).n}
    (hy : y ∈ graphPieceOf D cert x) : graphPieceOf D cert y = graphPieceOf D cert x := by
  have hxy := (Finset.mem_filter.mp hy).2
  ext z; simp only [graphPieceOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hyz => reachableIn_trans hxy hyz, fun hxz => reachableIn_trans (reachableIn_symm hxy) hxz⟩

theorem mem_graphPieceOf_ne_root {x y : Fin (auxGraph D cert).n}
    (hx : x ≠ auxRoot D cert) (hy : y ∈ graphPieceOf D cert x) : y ≠ auxRoot D cert := by
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hy).2
  have haux : ∀ {a c : Fin (auxGraph D cert).n} (q : (auxGraph D cert).toMultigraph.Walk a c),
      WalkUsesOnly (graphPieceEdgeSet D cert) q → a ≠ auxRoot D cert → c ≠ auxRoot D cert := by
    intro a c q hq ha
    induction q with
    | nil _ => exact ha
    | cons i hstep rest ih =>
      have hi := (Finset.mem_filter.mp hq.1).2
      apply ih hq.2
      rcases hstep with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hi.2.1
      · exact hi.1
  exact haux p hp hx

theorem mem_treePieceOf_ne_root {x y : Fin (auxGraph D cert).n}
    (hx : x ≠ auxRoot D cert) (hy : y ∈ treePieceOf D cert x) : y ≠ auxRoot D cert :=
  mem_graphPieceOf_ne_root D cert hx (treePieceOf_subset_graphPieceOf D cert x hy)

/-- The canonical root of the tree piece `treePieceOf x`: the unique vertex minimizing depth
in `auxRooted D cert`. -/
noncomputable def treePieceRoot (x : Fin (auxGraph D cert).n) : Fin (auxGraph D cert).n :=
  ((treePieceOf D cert x).exists_min_image (auxRooted D cert).depth
    (treePieceOf_nonempty D cert x)).choose

theorem treePieceRoot_mem (x : Fin (auxGraph D cert).n) :
    treePieceRoot D cert x ∈ treePieceOf D cert x :=
  ((treePieceOf D cert x).exists_min_image (auxRooted D cert).depth
    (treePieceOf_nonempty D cert x)).choose_spec.1

theorem treePieceRoot_depth_min (x : Fin (auxGraph D cert).n) :
    ∀ y ∈ treePieceOf D cert x,
      (auxRooted D cert).depth (treePieceRoot D cert x) ≤ (auxRooted D cert).depth y :=
  ((treePieceOf D cert x).exists_min_image (auxRooted D cert).depth
    (treePieceOf_nonempty D cert x)).choose_spec.2

/-- Every vertex in `treePieceOf x` has `treePieceRoot x` as an ancestor in `T'`. -/
theorem treePieceRoot_isAncestor {x y : Fin (auxGraph D cert).n}
    (hy : y ∈ treePieceOf D cert x) :
    (auxRooted D cert).IsAncestor (treePieceRoot D cert x) y := by
  set rt := treePieceRoot D cert x
  have hrt_mem : rt ∈ treePieceOf D cert x := treePieceRoot_mem D cert x
  have hrt_min := treePieceRoot_depth_min D cert x
  have hrt_y : ReachableIn (auxGraph D cert).toMultigraph (treePieceEdgeSet D cert) rt y :=
    reachableIn_trans (reachableIn_symm (Finset.mem_filter.mp hrt_mem).2)
      (Finset.mem_filter.mp hy).2
  have htp_tp : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) rt y) := by
    obtain ⟨w, hw⟩ := hrt_y
    rw [walkUsesOnly_iff_mem_edgeList]
    intro e he
    have hew := treePath_edgeList_subset_of_walk (auxMST D cert) w
      (walkUsesOnly_mono (treePieceEdgeSet_subset_auxMST D cert) hw) he
    exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw e hew
  obtain ⟨m, hm_rty, hm_yr, hm_rrt⟩ := treePath_median (auxMST D cert) rt y (auxRoot D cert)
  have hsp_rtr := treePath_split (auxMST D cert)
    (by rw [← treePath_reverse (auxMST D cert) (auxRoot D cert) rt, walk_support_reverse_mem]
        exact hm_rrt)
  have hdep_m : (auxRooted D cert).depth m ≤ (auxRooted D cert).depth rt := by
    change (treePath (auxMST D cert) m (auxRoot D cert)).edges ≤
      (treePath (auxMST D cert) rt (auxRoot D cert)).edges
    rw [← hsp_rtr, walk_append_edges]; omega
  have hm_mem : m ∈ treePieceOf D cert x := by
    have hsp := treePath_split (auxMST D cert) hm_rty
    have hrm : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) rt m) :=
      ((walkUsesOnly_append _ _).mp (hsp ▸ htp_tp)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ m,
      reachableIn_trans (Finset.mem_filter.mp hrt_mem).2 ⟨treePath (auxMST D cert) rt m, hrm⟩⟩
  have hdeq : (auxRooted D cert).depth m = (auxRooted D cert).depth rt :=
    le_antisymm hdep_m (hrt_min m hm_mem)
  have hmt : m = rt := by
    have h0 : (treePath (auxMST D cert) rt m).edges = 0 := by
      change (treePath (auxMST D cert) m (auxRoot D cert)).edges =
        (treePath (auxMST D cert) rt (auxRoot D cert)).edges at hdeq
      rw [← hsp_rtr, walk_append_edges] at hdeq; omega
    cases hpm : treePath (auxMST D cert) rt m with
    | nil _ => rfl
    | cons _ _ _ => rw [hpm] at h0; simp [Multigraph.Walk.edges] at h0
  subst hmt
  have hanc_of_mem : ∀ k (u : Fin (auxGraph D cert).n), (auxRooted D cert).depth u = k →
      ∀ a ∈ (treePath (auxMST D cert) u (auxRoot D cert)).support,
        (auxRooted D cert).IsAncestor a u := by
    intro k
    induction k with
    | zero =>
      intro u hu a ha
      cases hp : (auxRooted D cert).parent u with
      | none =>
        have hur := (treeParent_eq_none_iff (auxMST D cert) (auxRoot D cert) u).mp hp
        subst hur; rw [treePath_self] at ha
        simp only [Multigraph.Walk.support, List.mem_singleton] at ha; subst ha
        exact (auxRooted D cert).isAncestor_refl _
      | some p => have := (auxRooted D cert).depth_parent u p hp; omega
    | succ k ih =>
      intro u hu a ha
      cases hp : (auxRooted D cert).parent u with
      | none => have := (auxRooted D cert).depth_root u hp; omega
      | some p =>
        obtain ⟨_, _, _, _, _, htp⟩ := treeParent_some_spec (auxMST D cert) (auxRoot D cert) u p hp
        rw [htp] at ha
        simp only [Multigraph.Walk.support, List.mem_cons] at ha
        rcases ha with rfl | ha'
        · exact (auxRooted D cert).isAncestor_refl _
        · exact (auxRooted D cert).isAncestor_trans
            (ih p (by have := (auxRooted D cert).depth_parent u p hp; omega) a ha')
            ((auxRooted D cert).isAncestor_parent hp)
  exact hanc_of_mem _ y rfl rt hm_yr

theorem treePieceRoot_eq_of_mem {x y : Fin (auxGraph D cert).n}
    (hy : y ∈ treePieceOf D cert x) :
    treePieceRoot D cert y = treePieceRoot D cert x := by
  have heq := treePieceOf_eq_of_mem D cert hy
  have h1 : (auxRooted D cert).IsAncestor (treePieceRoot D cert x) (treePieceRoot D cert y) :=
    treePieceRoot_isAncestor D cert (heq ▸ treePieceRoot_mem D cert y)
  have h2 : (auxRooted D cert).IsAncestor (treePieceRoot D cert y) (treePieceRoot D cert x) :=
    treePieceRoot_isAncestor D cert (heq.symm ▸ treePieceRoot_mem D cert x)
  exact (auxRooted D cert).isAncestor_antisymm h2 h1

theorem treePieceRoot_idemp (x : Fin (auxGraph D cert).n) :
    treePieceRoot D cert (treePieceRoot D cert x) = treePieceRoot D cert x :=
  treePieceRoot_eq_of_mem D cert (treePieceRoot_mem D cert x)

theorem treePieceRoot_cut {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert) :
    let rt := treePieceRoot D cert x
    rt ≠ auxRoot D cert ∧
    ∀ p, (auxRooted D cert).parent rt = some p →
      p = auxRoot D cert ∨ ¬ rangesOverlap D cert p rt := by
  set rt := treePieceRoot D cert x
  have hrt_mem := treePieceRoot_mem D cert x
  have hrt_ne : rt ≠ auxRoot D cert := mem_treePieceOf_ne_root D cert hx hrt_mem
  refine ⟨hrt_ne, fun p hp => ?_⟩
  by_cases hpr : p = auxRoot D cert
  · exact Or.inl hpr
  · right
    intro hov
    obtain ⟨e, heT, hstep, _, _, _⟩ :=
      treeParent_some_spec (auxMST D cert) (auxRoot D cert) rt p hp
    have he_tp : e ∈ treePieceEdgeSet D cert := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, heT, ?_⟩
      rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; exact ⟨hrt_ne, hpr, rangesOverlap_symm D cert hov⟩
      · rw [hu, hv]; exact ⟨hpr, hrt_ne, hov⟩
    have hp_mem : p ∈ treePieceOf D cert x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p,
        reachableIn_trans (Finset.mem_filter.mp hrt_mem).2 (reachableIn_of_edge he_tp hstep)⟩
    have hmin : (auxRooted D cert).depth rt ≤ (auxRooted D cert).depth p :=
      treePieceRoot_depth_min D cert x p hp_mem
    have hdep := (auxRooted D cert).depth_parent rt p hp
    omega

/-- Canonical set of all distinct tree-piece roots (in bijection with tree pieces of `T' - rootA`). -/
noncomputable def treePieceRoots : Finset (Fin (auxGraph D cert).n) :=
  (nonRootVerts D cert).image (treePieceRoot D cert)

theorem treePieceRoots_subset_nonRoot : treePieceRoots D cert ⊆ nonRootVerts D cert := by
  intro rt hrt
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hrt
  exact (mem_nonRootVerts_iff D cert _).mpr
    (mem_treePieceOf_ne_root D cert ((mem_nonRootVerts_iff D cert x).mp hx)
      (treePieceRoot_mem D cert x))

theorem treePieceRoots_card_le : (treePieceRoots D cert).card ≤ G.n :=
  (Finset.card_le_card (treePieceRoots_subset_nonRoot D cert)).trans (nonRootVerts_card_le D cert)

/-- Canonical representative of the graph piece `graphPieceOf x`: the element of minimum `.val`. -/
noncomputable def graphPieceRep (x : Fin (auxGraph D cert).n) : Fin (auxGraph D cert).n :=
  ((graphPieceOf D cert x).exists_min_image (fun z => z.val)
    (graphPieceOf_nonempty D cert x)).choose

theorem graphPieceRep_mem (x : Fin (auxGraph D cert).n) :
    graphPieceRep D cert x ∈ graphPieceOf D cert x :=
  ((graphPieceOf D cert x).exists_min_image (fun z => z.val)
    (graphPieceOf_nonempty D cert x)).choose_spec.1

theorem graphPieceRep_min (x : Fin (auxGraph D cert).n) :
    ∀ y ∈ graphPieceOf D cert x, (graphPieceRep D cert x).val ≤ y.val :=
  ((graphPieceOf D cert x).exists_min_image (fun z => z.val)
    (graphPieceOf_nonempty D cert x)).choose_spec.2

theorem graphPieceRep_eq_of_mem {x y : Fin (auxGraph D cert).n}
    (hy : y ∈ graphPieceOf D cert x) :
    graphPieceRep D cert y = graphPieceRep D cert x := by
  have heq := graphPieceOf_eq_of_mem D cert hy
  have h1 := graphPieceRep_min D cert x (graphPieceRep D cert y) (heq ▸ graphPieceRep_mem D cert y)
  have h2 := graphPieceRep_min D cert y (graphPieceRep D cert x) (heq.symm ▸ graphPieceRep_mem D cert x)
  exact Fin.ext (le_antisymm h2 h1)

theorem graphPieceRep_eq_iff (x y : Fin (auxGraph D cert).n) :
    graphPieceRep D cert x = graphPieceRep D cert y ↔ y ∈ graphPieceOf D cert x := by
  constructor
  · intro h
    have h1 := graphPieceRep_mem D cert x
    have h2 := graphPieceRep_mem D cert y
    rw [h] at h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      reachableIn_trans (Finset.mem_filter.mp h1).2
        (reachableIn_symm (Finset.mem_filter.mp h2).2)⟩
  · intro hy; exact (graphPieceRep_eq_of_mem D cert hy).symm

theorem graphPieceRep_idemp (x : Fin (auxGraph D cert).n) :
    graphPieceRep D cert (graphPieceRep D cert x) = graphPieceRep D cert x :=
  graphPieceRep_eq_of_mem D cert (graphPieceRep_mem D cert x)

/-- Canonical set of all distinct graph-piece representatives. -/
noncomputable def graphPieceReps : Finset (Fin (auxGraph D cert).n) :=
  (nonRootVerts D cert).image (graphPieceRep D cert)

theorem graphPieceReps_subset_nonRoot : graphPieceReps D cert ⊆ nonRootVerts D cert := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  exact (mem_nonRootVerts_iff D cert _).mpr
    (mem_graphPieceOf_ne_root D cert ((mem_nonRootVerts_iff D cert x).mp hx)
      (graphPieceRep_mem D cert x))

theorem graphPieceOf_pairwiseDisjoint :
    Set.PairwiseDisjoint (graphPieceReps D cert : Set (Fin (auxGraph D cert).n))
      (graphPieceOf D cert) := by
  intro c₁ hc₁ c₂ hc₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
  have h1 := graphPieceRep_eq_of_mem D cert hz₁
  have h2 := graphPieceRep_eq_of_mem D cert hz₂
  rw [graphPieceRep_idemp] at h1 h2
  exact hne (h1.symm.trans h2)

theorem biUnion_graphPieceOf_eq_nonRoot :
    (graphPieceReps D cert).biUnion (graphPieceOf D cert) = nonRootVerts D cert := by
  ext z
  simp only [Finset.mem_biUnion, mem_nonRootVerts_iff]
  constructor
  · rintro ⟨c, hc, hzc⟩
    have hc_ne := (mem_nonRootVerts_iff D cert c).mp (graphPieceReps_subset_nonRoot D cert hc)
    exact mem_graphPieceOf_ne_root D cert hc_ne hzc
  · intro hz
    refine ⟨graphPieceRep D cert z,
      Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert z).mpr hz), ?_⟩
    exact (graphPieceRep_eq_iff D cert _ _).mp (graphPieceRep_idemp D cert z)

theorem sum_graphPiece_card :
    (∑ c ∈ graphPieceReps D cert, (graphPieceOf D cert c).card) = (nonRootVerts D cert).card := by
  rw [← Finset.card_biUnion (graphPieceOf_pairwiseDisjoint D cert),
    biUnion_graphPieceOf_eq_nonRoot]

/-- Tree-piece roots contained in graph piece `C = graphPieceOf D cert c`. -/
noncomputable def treePieceRootsIn (c : Fin (auxGraph D cert).n) :
    Finset (Fin (auxGraph D cert).n) :=
  (graphPieceOf D cert c).image (treePieceRoot D cert)

theorem treePieceOf_pairwiseDisjoint (c : Fin (auxGraph D cert).n) :
    Set.PairwiseDisjoint (treePieceRootsIn D cert c : Set (Fin (auxGraph D cert).n))
      (treePieceOf D cert) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hr₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hr₂
  have h1 := treePieceRoot_eq_of_mem D cert hz₁
  have h2 := treePieceRoot_eq_of_mem D cert hz₂
  rw [treePieceRoot_idemp] at h1 h2
  exact hne (h1.symm.trans h2)

theorem biUnion_treePieceOf_eq_graphPiece (c : Fin (auxGraph D cert).n) :
    (treePieceRootsIn D cert c).biUnion (treePieceOf D cert) = graphPieceOf D cert c := by
  ext z
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨rt, hrt, hz⟩
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hrt
    have hrt_C : treePieceRoot D cert x ∈ graphPieceOf D cert c := by
      rw [← graphPieceOf_eq_of_mem D cert hxC]
      exact treePieceOf_subset_graphPieceOf D cert x (treePieceRoot_mem D cert x)
    rw [← graphPieceOf_eq_of_mem D cert hrt_C]
    exact treePieceOf_subset_graphPieceOf D cert _ hz
  · intro hzC
    refine ⟨treePieceRoot D cert z, Finset.mem_image_of_mem _ hzC, ?_⟩
    rw [treePieceOf_eq_of_mem D cert (treePieceRoot_mem D cert z)]
    exact self_mem_treePieceOf D cert z

theorem sum_treePiece_card_in (c : Fin (auxGraph D cert).n) :
    (∑ rt ∈ treePieceRootsIn D cert c, (treePieceOf D cert rt).card) =
      (graphPieceOf D cert c).card := by
  rw [← Finset.card_biUnion (treePieceOf_pairwiseDisjoint D cert c),
    biUnion_treePieceOf_eq_graphPiece]

end Pieces

/-! ## Section 2: Lemma 7.3 (`lem:span`) — Octave Spans, Dyadic Grids, `q_v`, and `U_v^+` -/

section LemmaSpan

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- **Lemma 7.3 (`lem:span`), Tree-piece root bound**:
At every tree-piece root `x`, `R_x ≤ (17 / 16) * r_x`. -/
theorem treePieceRoot_R_le {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    (hcut : ∀ p, (auxRooted D cert).parent x = some p →
      p = auxRoot D cert ∨ ¬ rangesOverlap D cert p x) :
    auxR D cert x ≤ (17 / 16 : ℝ) * auxr D cert x := by
  cases hp : (auxRooted D cert).parent x with
  | none =>
    exact absurd ((treeParent_eq_none_iff (auxMST D cert) (auxRoot D cert) x).mp hp) hx
  | some p =>
    obtain ⟨e, _, _, hR, hr⟩ := auxRooted_parent_eq D cert hp
    rcases hcut p hp with rfl | hnot
    · rw [auxR_root] at hR
      rw [auxr_root] at hr
      have hw := (auxGraph D cert).w_pos e
      rw [add_zero] at hR
      rw [max_eq_left (le_of_lt hw)] at hr
      linarith
    · have hp_le_x : auxr D cert p ≤ 16 * auxR D cert x := by
        have h1 := auxr_le_of_parent D cert hp
        have h2 := auxr_le_auxR D cert x
        have h3 := auxR_nonneg D cert x
        linarith
      have hgt : 16 * auxR D cert p < auxr D cert x := by
        by_contra hle; push Not at hle
        exact hnot ⟨hle, hp_le_x⟩
      have hrp_lt : auxr D cert p < auxr D cert x := by
        have h1 := auxr_le_auxR D cert p
        have h2 := auxR_nonneg D cert p
        linarith
      have hw_eq : (auxGraph D cert).w e = auxr D cert x := by
        rcases le_total ((auxGraph D cert).w e) (auxr D cert p) with hle | hle
        · rw [max_eq_right hle] at hr; linarith
        · rw [max_eq_left hle] at hr; exact hr.symm
      linarith

/-- **Lemma 7.3 (`lem:span`), Included tree-edge growth bound**:
Along every included parent--child tree edge `(p, v)`, `R_v ≤ 17 * R_p`. -/
theorem treePieceEdge_R_le {p v : Fin (auxGraph D cert).n}
    (hp : (auxRooted D cert).parent v = some p)
    (hov : rangesOverlap D cert p v) :
    auxR D cert v ≤ 17 * auxR D cert p := by
  obtain ⟨e, _, _, hR, hr⟩ := auxRooted_parent_eq D cert hp
  have hw_le : (auxGraph D cert).w e ≤ auxr D cert v := by
    rw [hr]; exact le_max_left _ _
  have hrv : auxr D cert v ≤ 16 * auxR D cert p := hov.1
  linarith

/-- Along a tree piece `P` rooted at `rt`, every `y ∈ P` satisfies
`R_y ≤ 17 ^ (depth y - depth rt) * R_rt` and `depth y - depth rt + 1 ≤ |P|`. -/
theorem treePiece_R_le_pow {x y : Fin (auxGraph D cert).n}
    (hx : x ≠ auxRoot D cert) (hy : y ∈ treePieceOf D cert x) :
    let rt := treePieceRoot D cert x
    auxr D cert rt ≤ auxr D cert y ∧
    auxR D cert y ≤ (17 : ℝ) ^ (treePieceOf D cert x).card * auxr D cert rt := by
  set rt := treePieceRoot D cert x
  have hanc : (auxRooted D cert).IsAncestor rt y := treePieceRoot_isAncestor D cert hy
  refine ⟨auxr_le_of_isAncestor D cert hanc, ?_⟩
  -- Every vertex on the ancestor chain from `rt` to `y` lies in `treePieceOf D cert x`.
  have hchain_mem : ∀ z, (auxRooted D cert).IsAncestor rt z → (auxRooted D cert).IsAncestor z y →
      z ∈ treePieceOf D cert x := by
    intro z hrtz hzy
    have hz_tp := rootedOfTree_mem_treePath_of_isAncestor (auxMST D cert) (auxRoot D cert)
      rt y hanc z hrtz hzy
    have hrt_mem := treePieceRoot_mem D cert x
    have hrt_y : ReachableIn (auxGraph D cert).toMultigraph (treePieceEdgeSet D cert) rt y :=
      reachableIn_trans (reachableIn_symm (Finset.mem_filter.mp hrt_mem).2)
        (Finset.mem_filter.mp hy).2
    obtain ⟨w, hw⟩ := hrt_y
    have htp_tp : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) rt y) := by
      rw [walkUsesOnly_iff_mem_edgeList]
      intro e he
      have hew := treePath_edgeList_subset_of_walk (auxMST D cert) w
        (walkUsesOnly_mono (treePieceEdgeSet_subset_auxMST D cert) hw) he
      exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw e hew
    have hsp := treePath_split (auxMST D cert) hz_tp
    have hrz : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) rt z) :=
      ((walkUsesOnly_append _ _).mp (hsp ▸ htp_tp)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      reachableIn_trans (Finset.mem_filter.mp hrt_mem).2 ⟨treePath (auxMST D cert) rt z, hrz⟩⟩
  -- Growth bound by induction on `d = depth y - depth rt`:
  have hgrow : ∀ d (u : Fin (auxGraph D cert).n),
      (auxRooted D cert).IsAncestor rt u →
      u ∈ treePieceOf D cert x →
      (auxRooted D cert).depth u - (auxRooted D cert).depth rt = d →
      auxR D cert u ≤ (17 : ℝ) ^ d * auxR D cert rt := by
    intro d
    induction d with
    | zero =>
      intro u hu _ hd
      have hdeq : (auxRooted D cert).depth rt = (auxRooted D cert).depth u := by
        have := hu.1; omega
      have heq := (auxRooted D cert).isAncestor_of_eq_depth hu ((auxRooted D cert).isAncestor_refl u) hdeq
      rw [heq]; simp
    | succ d ih =>
      intro u hu huP hd
      have hne : rt ≠ u := fun h => by subst h; omega
      cases hp : (auxRooted D cert).parent u with
      | none => have := (auxRooted D cert).depth_root u hp; have := hu.1; omega
      | some p =>
        have hdp := (auxRooted D cert).depth_parent u p hp
        have hrtp := (auxRooted D cert).isAncestor_of_parent_ne hp hu hne
        have hpP : p ∈ treePieceOf D cert x := by
          have hrt_u : ReachableIn (auxGraph D cert).toMultigraph (treePieceEdgeSet D cert) rt u :=
            reachableIn_trans (reachableIn_symm (Finset.mem_filter.mp (treePieceRoot_mem D cert x)).2)
              (Finset.mem_filter.mp huP).2
          have hp_tp := rootedOfTree_mem_treePath_of_isAncestor (auxMST D cert) (auxRoot D cert)
            rt u hu p hrtp ((auxRooted D cert).isAncestor_parent hp)
          obtain ⟨w, hw⟩ := hrt_u
          have htp_tp : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) rt u) := by
            rw [walkUsesOnly_iff_mem_edgeList]
            intro e he
            have hew := treePath_edgeList_subset_of_walk (auxMST D cert) w
              (walkUsesOnly_mono (treePieceEdgeSet_subset_auxMST D cert) hw) he
            exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw e hew
          have hsp := treePath_split (auxMST D cert) hp_tp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p,
            reachableIn_trans (Finset.mem_filter.mp (treePieceRoot_mem D cert x)).2
              ⟨treePath (auxMST D cert) rt p, ((walkUsesOnly_append _ _).mp (hsp ▸ htp_tp)).1⟩⟩
        -- The tree edge `(p, u)` must lie in `treePieceEdgeSet` (so `rangesOverlap p u`)!
        obtain ⟨e, heT, hstep, _, _, _⟩ :=
          treeParent_some_spec (auxMST D cert) (auxRoot D cert) u p hp
        have hov : rangesOverlap D cert p u := by
          have hpu : ReachableIn (auxGraph D cert).toMultigraph (treePieceEdgeSet D cert) u p :=
            reachableIn_trans (reachableIn_symm (Finset.mem_filter.mp huP).2)
              (Finset.mem_filter.mp hpP).2
          obtain ⟨w, hw⟩ := hpu
          have he_w : e ∈ w.edgeList :=
            treePath_edgeList_subset_of_walk (auxMST D cert) w
              (walkUsesOnly_mono (treePieceEdgeSet_subset_auxMST D cert) hw)
              (by rw [treePath_of_edge (auxMST D cert) heT hstep]; simp [Multigraph.Walk.edgeList])
          have he_tp : e ∈ treePieceEdgeSet D cert :=
            (walkUsesOnly_iff_mem_edgeList _ w).mp hw e he_w
          have hov_e := (Finset.mem_filter.mp he_tp).2.2.2.2
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact rangesOverlap_symm D cert hov_e
          · exact hov_e
        have hstepR := treePieceEdge_R_le D cert hp hov
        have hih := ih p hrtp hpP (by have := hrtp.1; omega)
        calc auxR D cert u ≤ 17 * auxR D cert p := hstepR
          _ ≤ 17 * ((17 : ℝ) ^ d * auxR D cert rt) := mul_le_mul_of_nonneg_left hih (by norm_num)
          _ = (17 : ℝ) ^ (d + 1) * auxR D cert rt := by rw [pow_succ]; ring
  -- Bound `depth y - depth rt + 1 ≤ (treePieceOf D cert x).card`:
  have hd_lt : (auxRooted D cert).depth y - (auxRooted D cert).depth rt + 1 ≤
      (treePieceOf D cert x).card := by
    let f : Fin ((auxRooted D cert).depth y - (auxRooted D cert).depth rt + 1) →
        Fin (auxGraph D cert).n :=
      fun i => (auxRooted D cert).ancestorAt y ((auxRooted D cert).depth rt + i.val)
    have hinj : Function.Injective f := by
      intro i j hij
      have hdi : (auxRooted D cert).depth (f i) = (auxRooted D cert).depth rt + i.val :=
        (auxRooted D cert).depth_ancestorAt (by have := i.isLt; have := hanc.1; omega)
      have hdj : (auxRooted D cert).depth (f j) = (auxRooted D cert).depth rt + j.val :=
        (auxRooted D cert).depth_ancestorAt (by have := j.isLt; have := hanc.1; omega)
      rw [hij] at hdi; exact Fin.ext (by omega)
    have hsub : Finset.univ.image f ⊆ treePieceOf D cert x := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hle_i : (auxRooted D cert).depth rt + i.val ≤ (auxRooted D cert).depth y := by
        have := i.isLt; have := hanc.1; omega
      have hfi_y : (auxRooted D cert).IsAncestor (f i) y :=
        (auxRooted D cert).isAncestor_ancestorAt hle_i
      have hdi : (auxRooted D cert).depth (f i) = (auxRooted D cert).depth rt + i.val :=
        (auxRooted D cert).depth_ancestorAt hle_i
      have hrt_fi : (auxRooted D cert).IsAncestor rt (f i) := by
        have ha := (auxRooted D cert).isAncestor_ancestorAt (v := f i)
          (d := (auxRooted D cert).depth rt) (by omega)
        have ha_y := (auxRooted D cert).isAncestor_trans ha hfi_y
        have hda := (auxRooted D cert).depth_ancestorAt (v := f i)
          (d := (auxRooted D cert).depth rt) (by omega)
        have heq := (auxRooted D cert).isAncestor_of_eq_depth ha_y hanc hda
        rwa [heq] at ha
      exact hchain_mem (f i) hrt_fi hfi_y
    calc (auxRooted D cert).depth y - (auxRooted D cert).depth rt + 1
        = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (treePieceOf D cert x).card := Finset.card_le_card hsub
  obtain ⟨hrt_ne, hrt_cut⟩ := treePieceRoot_cut D cert hx
  have hrt_R := treePieceRoot_R_le D cert hrt_ne hrt_cut
  have h1 := hgrow _ y hanc hy rfl
  have hpow_le : (17 : ℝ) ^ ((auxRooted D cert).depth y - (auxRooted D cert).depth rt) * (17 / 16 : ℝ) ≤
      (17 : ℝ) ^ (treePieceOf D cert x).card := by
    have hcard_ge : (auxRooted D cert).depth y - (auxRooted D cert).depth rt + 1 ≤
        (treePieceOf D cert x).card := hd_lt
    calc (17 : ℝ) ^ ((auxRooted D cert).depth y - (auxRooted D cert).depth rt) * (17 / 16 : ℝ)
        ≤ (17 : ℝ) ^ ((auxRooted D cert).depth y - (auxRooted D cert).depth rt) * 17 := by
          have : (0 : ℝ) ≤ (17 : ℝ) ^ ((auxRooted D cert).depth y - (auxRooted D cert).depth rt) := by
            positivity
          linarith
      _ = (17 : ℝ) ^ ((auxRooted D cert).depth y - (auxRooted D cert).depth rt + 1) := by
          rw [pow_succ]
      _ ≤ (17 : ℝ) ^ (treePieceOf D cert x).card :=
          pow_le_pow_right₀ (by norm_num) hcard_ge
  calc auxR D cert y
      ≤ (17 : ℝ) ^ ((auxRooted D cert).depth y - (auxRooted D cert).depth rt) * auxR D cert rt := h1
    _ ≤ (17 : ℝ) ^ ((auxRooted D cert).depth y - (auxRooted D cert).depth rt) *
          ((17 / 16 : ℝ) * auxr D cert rt) :=
        mul_le_mul_of_nonneg_left hrt_R (by positivity)
    _ = ((17 : ℝ) ^ ((auxRooted D cert).depth y - (auxRooted D cert).depth rt) * (17 / 16 : ℝ)) *
          auxr D cert rt := by ring
    _ ≤ (17 : ℝ) ^ (treePieceOf D cert x).card * auxr D cert rt :=
        mul_le_mul_of_nonneg_right hpow_le (auxr_nonneg D cert rt)

/-- Minimum `auxr` over a graph piece `graphPieceOf c`. -/
noncomputable def pieceMinR (c : Fin (auxGraph D cert).n) : ℝ :=
  (graphPieceOf D cert c).inf' (graphPieceOf_nonempty D cert c) (auxr D cert)

/-- Maximum `auxR` over a graph piece `graphPieceOf c`. -/
noncomputable def pieceMaxR (c : Fin (auxGraph D cert).n) : ℝ :=
  (graphPieceOf D cert c).sup' (graphPieceOf_nonempty D cert c) (auxR D cert)

theorem pieceMinR_le {c v : Fin (auxGraph D cert).n} (hv : v ∈ graphPieceOf D cert c) :
    pieceMinR D cert c ≤ auxr D cert v :=
  Finset.inf'_le (f := auxr D cert) hv

theorem le_pieceMaxR {c v : Fin (auxGraph D cert).n} (hv : v ∈ graphPieceOf D cert c) :
    auxR D cert v ≤ pieceMaxR D cert c :=
  Finset.le_sup' (f := auxR D cert) hv

theorem pieceMinR_pos {c : Fin (auxGraph D cert).n} (hc : c ≠ auxRoot D cert) :
    0 < pieceMinR D cert c := by
  obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_inf' (graphPieceOf_nonempty D cert c) (auxr D cert)
  change pieceMinR D cert c = auxr D cert v at hveq
  rw [hveq]
  exact auxr_pos_of_ne_root D cert (mem_graphPieceOf_ne_root D cert hc hv)

theorem pieceMinR_le_pieceMaxR (c : Fin (auxGraph D cert).n) :
    pieceMinR D cert c ≤ pieceMaxR D cert c :=
  (pieceMinR_le D cert (self_mem_graphPieceOf D cert c)).trans
    ((auxr_le_auxR D cert c).trans (le_pieceMaxR D cert (self_mem_graphPieceOf D cert c)))

/-- **Graph-Piece Octave Span Bound (Lemma 7.3)**:
For every non-root graph piece `C = graphPieceOf c`,
`log₂(max_C R / min_C r) ≤ 9 * |C|`. -/
theorem graphPiece_log_span_le {c : Fin (auxGraph D cert).n} (hc : c ≠ auxRoot D cert) :
    Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c) ≤
      9 * ((graphPieceOf D cert c).card : ℝ) := by
  set S := treePieceRootsIn D cert c
  let tpMax : Fin (auxGraph D cert).n → ℝ := fun rt =>
    (treePieceOf D cert rt).sup' (treePieceOf_nonempty D cert rt) (auxR D cert)
  let a : Fin (auxGraph D cert).n → ℝ := fun rt => Real.logb 2 (auxr D cert rt) - 2
  let bFn : Fin (auxGraph D cert).n → ℝ := fun rt => Real.logb 2 (tpMax rt) + 2
  let adj : Fin (auxGraph D cert).n → Fin (auxGraph D cert).n → Prop := fun r₁ r₂ =>
    ∃ u ∈ treePieceOf D cert r₁, ∃ v ∈ treePieceOf D cert r₂, rangesOverlap D cert u v
  have hrt_ne : ∀ rt ∈ S, rt ≠ auxRoot D cert := by
    intro rt hrt
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hrt
    exact mem_treePieceOf_ne_root D cert (mem_graphPieceOf_ne_root D cert hc hxC)
      (treePieceRoot_mem D cert x)
  have hle : ∀ rt ∈ S, a rt ≤ bFn rt := by
    intro rt hrt
    have hpos := auxr_pos_of_ne_root D cert (hrt_ne rt hrt)
    have hle1 : auxr D cert rt ≤ tpMax rt :=
      (auxr_le_auxR D cert rt).trans (Finset.le_sup' (f := auxR D cert) (self_mem_treePieceOf D cert rt))
    have hlog : Real.logb 2 (auxr D cert rt) ≤ Real.logb 2 (tpMax rt) :=
      Real.logb_le_logb_of_le (by norm_num) hpos hle1
    dsimp only [a, bFn]; linarith
  have hadj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, adj r₁ r₂ → a r₂ ≤ bFn r₁ := by
    intro r₁ hr₁ r₂ hr₂ ⟨u, hu, v, hv, hov⟩
    have hr₁_ne := hrt_ne r₁ hr₁
    have hr₂_ne := hrt_ne r₂ hr₂
    obtain ⟨x₁, _, hx₁_eq⟩ := Finset.mem_image.mp hr₁
    obtain ⟨x₂, _, hx₂_eq⟩ := Finset.mem_image.mp hr₂
    have hrt₂_le_v : auxr D cert r₂ ≤ auxr D cert v := by
      have h1 := treePieceRoot_isAncestor D cert hv
      rw [← hx₂_eq, treePieceRoot_idemp, hx₂_eq] at h1
      exact auxr_le_of_isAncestor D cert h1
    have hu_le_max : auxR D cert u ≤ tpMax r₁ := Finset.le_sup' (f := auxR D cert) hu
    have h16 : auxr D cert r₂ ≤ 16 * tpMax r₁ := by linarith [hov.1]
    have hlog : Real.logb 2 (auxr D cert r₂) ≤ Real.logb 2 (16 * tpMax r₁) :=
      Real.logb_le_logb_of_le (by norm_num) (auxr_pos_of_ne_root D cert hr₂_ne) h16
    have htp_pos : 0 < tpMax r₁ :=
      lt_of_lt_of_le (auxR_pos_of_ne_root D cert hr₁_ne)
        (Finset.le_sup' (f := auxR D cert) (self_mem_treePieceOf D cert r₁))
    have h16_eq : Real.logb 2 (16 * tpMax r₁) = 4 + Real.logb 2 (tpMax r₁) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_mul (by positivity) (ne_of_gt htp_pos),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    dsimp only [a, bFn]; linarith
  obtain ⟨vmin, hvminC, hvmin_eq⟩ :=
    Finset.exists_mem_eq_inf' (graphPieceOf_nonempty D cert c) (auxr D cert)
  obtain ⟨vmax, hvmaxC, hvmax_eq⟩ :=
    Finset.exists_mem_eq_sup' (graphPieceOf_nonempty D cert c) (auxR D cert)
  set rmin := treePieceRoot D cert vmin
  set rmax := treePieceRoot D cert vmax
  have hrminS : rmin ∈ S := Finset.mem_image_of_mem _ hvminC
  have hrmaxS : rmax ∈ S := Finset.mem_image_of_mem _ hvmaxC
  -- Build a `ReflTransGen` chain in `S` from `rmin` to `rmax` from the graph-piece walk `vmin → vmax`:
  have hconn : Relation.ReflTransGen (fun r₁ r₂ => r₁ ∈ S ∧ r₂ ∈ S ∧ adj r₁ r₂) rmin rmax := by
    have hwalk : ∀ {u v : Fin (auxGraph D cert).n} (p : (auxGraph D cert).toMultigraph.Walk u v),
        WalkUsesOnly (graphPieceEdgeSet D cert) p → u ∈ graphPieceOf D cert c →
        Relation.ReflTransGen (fun r₁ r₂ => r₁ ∈ S ∧ r₂ ∈ S ∧ adj r₁ r₂)
          (treePieceRoot D cert u) (treePieceRoot D cert v) := by
      intro u v p hp huC
      induction p with
      | nil _ => exact Relation.ReflTransGen.refl
      | @cons x₀ y₀ z₀ i hstep rest ih =>
        have hi := (Finset.mem_filter.mp hp.1).2
        have hyC : y₀ ∈ graphPieceOf D cert c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y₀,
            reachableIn_trans (Finset.mem_filter.mp huC).2 (reachableIn_of_edge hp.1 hstep)⟩
        have hov : rangesOverlap D cert x₀ y₀ := by
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hi.2.2
          · exact rangesOverlap_symm D cert hi.2.2
        have hx_in : x₀ ∈ treePieceOf D cert (treePieceRoot D cert x₀) := by
          rw [treePieceOf_eq_of_mem D cert (treePieceRoot_mem D cert x₀)]
          exact self_mem_treePieceOf D cert x₀
        have hy_in : y₀ ∈ treePieceOf D cert (treePieceRoot D cert y₀) := by
          rw [treePieceOf_eq_of_mem D cert (treePieceRoot_mem D cert y₀)]
          exact self_mem_treePieceOf D cert y₀
        exact Relation.ReflTransGen.head
          ⟨Finset.mem_image_of_mem _ huC, Finset.mem_image_of_mem _ hyC, x₀, hx_in, y₀, hy_in, hov⟩
          (ih hp.2 hyC)
    obtain ⟨p, hp⟩ := reachableIn_trans (reachableIn_symm (Finset.mem_filter.mp hvminC).2)
      (Finset.mem_filter.mp hvmaxC).2
    exact hwalk p hp hvminC
  have hinterv := connected_overlapping_intervals S a bFn adj hle hadj hrminS hconn
  -- Bound each summand `bFn rt - a rt ≤ 9 * (treePieceOf rt).card`:
  have hterm : ∀ rt ∈ S, bFn rt - a rt ≤ 9 * ((treePieceOf D cert rt).card : ℝ) := by
    intro rt hrt
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hrt
    have hrt_ne' := hrt_ne (treePieceRoot D cert x) (Finset.mem_image_of_mem _ hxC)
    obtain ⟨y, hy_tp, hy_eq⟩ :=
      Finset.exists_mem_eq_sup' (treePieceOf_nonempty D cert (treePieceRoot D cert x)) (auxR D cert)
    have htp_eq : treePieceOf D cert (treePieceRoot D cert x) = treePieceOf D cert x :=
      treePieceOf_eq_of_mem D cert (treePieceRoot_mem D cert x)
    have hy_tp' : y ∈ treePieceOf D cert x := htp_eq ▸ hy_tp
    have hx_ne : x ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hc hxC
    have hpow := (treePiece_R_le_pow D cert hx_ne hy_tp').2
    have h17 : (17 : ℝ) ^ (treePieceOf D cert x).card ≤
        (2 : ℝ) ^ (5 * (treePieceOf D cert x).card) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hmax_le : tpMax (treePieceRoot D cert x) ≤
        (2 : ℝ) ^ (5 * (treePieceOf D cert (treePieceRoot D cert x)).card) *
          auxr D cert (treePieceRoot D cert x) := by
      dsimp only [tpMax]; rw [hy_eq, htp_eq]
      exact hpow.trans (mul_le_mul_of_nonneg_right h17 (auxr_nonneg D cert _))
    have hlog : Real.logb 2 (tpMax (treePieceRoot D cert x)) ≤
        5 * ((treePieceOf D cert (treePieceRoot D cert x)).card : ℝ) +
          Real.logb 2 (auxr D cert (treePieceRoot D cert x)) := by
      have htp_pos : 0 < tpMax (treePieceRoot D cert x) :=
        lt_of_lt_of_le (auxR_pos_of_ne_root D cert hrt_ne')
          (Finset.le_sup' (f := auxR D cert) (self_mem_treePieceOf D cert _))
      calc Real.logb 2 (tpMax (treePieceRoot D cert x))
          ≤ Real.logb 2 ((2 : ℝ) ^ (5 * (treePieceOf D cert (treePieceRoot D cert x)).card) *
              auxr D cert (treePieceRoot D cert x)) :=
            Real.logb_le_logb_of_le (by norm_num) htp_pos hmax_le
        _ = Real.logb 2 ((2 : ℝ) ^ (5 * (treePieceOf D cert (treePieceRoot D cert x)).card)) +
              Real.logb 2 (auxr D cert (treePieceRoot D cert x)) :=
            Real.logb_mul (by positivity) (ne_of_gt (auxr_pos_of_ne_root D cert hrt_ne'))
        _ = 5 * ((treePieceOf D cert (treePieceRoot D cert x)).card : ℝ) +
              Real.logb 2 (auxr D cert (treePieceRoot D cert x)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
    have hcard1 : (1 : ℝ) ≤ ((treePieceOf D cert (treePieceRoot D cert x)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (treePieceOf_nonempty D cert _)
    dsimp only [a, bFn]; linarith
  -- Compare `logb 2 (pieceMaxR c / pieceMinR c)` to `bFn rmax - a rmin`:
  have hrmin_le_min : auxr D cert rmin ≤ pieceMinR D cert c := by
    change auxr D cert rmin ≤ (graphPieceOf D cert c).inf' _ (auxr D cert)
    rw [hvmin_eq]
    exact auxr_le_of_isAncestor D cert (treePieceRoot_isAncestor D cert (self_mem_treePieceOf D cert vmin))
  have hmax_le_rmax : pieceMaxR D cert c ≤ tpMax rmax := by
    change (graphPieceOf D cert c).sup' _ (auxR D cert) ≤ tpMax rmax
    rw [hvmax_eq]
    refine Finset.le_sup' (f := auxR D cert) ?_
    rw [treePieceOf_eq_of_mem D cert (treePieceRoot_mem D cert vmax)]
    exact self_mem_treePieceOf D cert vmax
  have hmin_pos := pieceMinR_pos D cert hc
  have hmax_pos : 0 < pieceMaxR D cert c := lt_of_lt_of_le hmin_pos (pieceMinR_le_pieceMaxR D cert c)
  have hlog_div : Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c) ≤ bFn rmax - a rmin := by
    rw [Real.logb_div (ne_of_gt hmax_pos) (ne_of_gt hmin_pos)]
    have h1 : Real.logb 2 (pieceMaxR D cert c) ≤ Real.logb 2 (tpMax rmax) :=
      Real.logb_le_logb_of_le (by norm_num) hmax_pos hmax_le_rmax
    have h2 : Real.logb 2 (auxr D cert rmin) ≤ Real.logb 2 (pieceMinR D cert c) :=
      Real.logb_le_logb_of_le (by norm_num) (auxr_pos_of_ne_root D cert (hrt_ne rmin hrminS)) hrmin_le_min
    dsimp only [a, bFn]; linarith
  have hsum_bound : (∑ rt ∈ S, (bFn rt - a rt)) ≤ 9 * ((graphPieceOf D cert c).card : ℝ) := by
    calc (∑ rt ∈ S, (bFn rt - a rt))
        ≤ ∑ rt ∈ S, 9 * ((treePieceOf D cert rt).card : ℝ) := Finset.sum_le_sum hterm
      _ = 9 * ∑ rt ∈ S, ((treePieceOf D cert rt).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = 9 * ((graphPieceOf D cert c).card : ℝ) := by
          rw [← Nat.cast_sum, sum_treePiece_card_in D cert c]
  exact hlog_div.trans (hinterv.trans hsum_bound)

/-- Dyadic grid origin `2^(-7) * min_C r` in graph piece `C = graphPieceOf c`. -/
noncomputable def gridOrigin (c : Fin (auxGraph D cert).n) : ℝ :=
  pieceMinR D cert c / 128

theorem gridOrigin_pos {c : Fin (auxGraph D cert).n} (hc : c ≠ auxRoot D cert) :
    0 < gridOrigin D cert c := by
  unfold gridOrigin; linarith [pieceMinR_pos D cert hc]

/-- Value of the `k`-th dyadic grid point in graph piece `C`: `2^k * (2^(-7) * min_C r)`. -/
noncomputable def gridVal (c : Fin (auxGraph D cert).n) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * gridOrigin D cert c

theorem gridVal_pos {c : Fin (auxGraph D cert).n} (hc : c ≠ auxRoot D cert) (k : ℕ) :
    0 < gridVal D cert c k := by
  unfold gridVal; have := gridOrigin_pos D cert hc; positivity

theorem gridVal_strictMono {c : Fin (auxGraph D cert).n} (hc : c ≠ auxRoot D cert) :
    StrictMono (gridVal D cert c) := by
  intro i j hij
  unfold gridVal
  have hpow : (2 : ℝ) ^ i < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) hij
  exact mul_lt_mul_of_pos_right hpow (gridOrigin_pos D cert hc)

/-- Number of dyadic grid points in graph piece `C`, extending 7 octaves below `min_C r`
and at least 2 octaves above `max_C R`. -/
noncomputable def gridLen (c : Fin (auxGraph D cert).n) : ℕ :=
  Nat.floor (Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c)) + 12

theorem gridLen_le {c : Fin (auxGraph D cert).n} (hc : c ≠ auxRoot D cert) :
    gridLen D cert c ≤ 21 * (graphPieceOf D cert c).card := by
  have hlog := graphPiece_log_span_le D cert hc
  have hfl : (Nat.floor (Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c)) : ℕ) ≤
      9 * (graphPieceOf D cert c).card := by
    have hnn : 0 ≤ Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c) := by
      apply Real.logb_nonneg (by norm_num)
      exact (one_le_div (pieceMinR_pos D cert hc)).mpr (pieceMinR_le_pieceMaxR D cert c)
    have h1 : ((Nat.floor (Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c)) : ℕ) : ℝ) ≤
        9 * ((graphPieceOf D cert c).card : ℝ) := (Nat.floor_le hnn).trans hlog
    exact_mod_cast h1
  have hcard1 : 1 ≤ (graphPieceOf D cert c).card :=
    Finset.card_pos.mpr (graphPieceOf_nonempty D cert c)
  unfold gridLen; omega

/-- **Lemma 7.3 (`lem:span`), Total grid size bound**:
Across all graph pieces `C`, the total number of dyadic grid points is `≤ 21 * N = O(N)`. -/
theorem sum_gridLen_le :
    (∑ c ∈ graphPieceReps D cert, gridLen D cert c) ≤ 21 * G.n := by
  calc (∑ c ∈ graphPieceReps D cert, gridLen D cert c)
      ≤ ∑ c ∈ graphPieceReps D cert, 21 * (graphPieceOf D cert c).card :=
        Finset.sum_le_sum fun c hc =>
          gridLen_le D cert ((mem_nonRootVerts_iff D cert c).mp (graphPieceReps_subset_nonRoot D cert hc))
    _ = 21 * ∑ c ∈ graphPieceReps D cert, (graphPieceOf D cert c).card :=
        (Finset.mul_sum _ _ _).symm
    _ = 21 * (nonRootVerts D cert).card := by rw [sum_graphPiece_card]
    _ ≤ 21 * G.n := Nat.mul_le_mul_left 21 (nonRootVerts_card_le D cert)

/-- Dyadic width grid index `qIdx v` in graph piece `C = graphPieceOf (graphPieceRep v)`. -/
noncomputable def qIdx (v : Fin (auxGraph D cert).n) : ℕ :=
  Nat.floor (Real.logb 2 (auxr D cert v / pieceMinR D cert (graphPieceRep D cert v))) + 2

/-- Dyadic width `q_v = gridVal C (qIdx v)` satisfying `32 * q_v ≤ r_v < 64 * q_v`. -/
noncomputable def qVal (v : Fin (auxGraph D cert).n) : ℝ :=
  gridVal D cert (graphPieceRep D cert v) (qIdx D cert v)

/-- Upper-marker grid index `uIdx v` in graph piece `C = graphPieceOf (graphPieceRep v)`. -/
noncomputable def uIdx (v : Fin (auxGraph D cert).n) : ℕ :=
  Nat.floor (Real.logb 2 (auxR D cert v / pieceMinR D cert (graphPieceRep D cert v))) + 8

/-- Upper marker `U_v^+ = gridVal C (uIdx v)` (first grid value strictly above `R_v`). -/
noncomputable def uVal (v : Fin (auxGraph D cert).n) : ℝ :=
  gridVal D cert (graphPieceRep D cert v) (uIdx D cert v)

theorem qVal_pos {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    0 < qVal D cert v :=
  gridVal_pos D cert (mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)) _

theorem uVal_pos {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    0 < uVal D cert v :=
  gridVal_pos D cert (mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)) _

theorem mem_graphPieceOf_rep (v : Fin (auxGraph D cert).n) :
    v ∈ graphPieceOf D cert (graphPieceRep D cert v) :=
  (graphPieceRep_eq_iff D cert _ _).mp (graphPieceRep_idemp D cert v)

theorem qIdx_lt_gridLen {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    qIdx D cert v < gridLen D cert (graphPieceRep D cert v) := by
  set c := graphPieceRep D cert v
  have hc : c ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
  have hvC := mem_graphPieceOf_rep D cert v
  have hmin_pos := pieceMinR_pos D cert hc
  have hdiv_le : auxr D cert v / pieceMinR D cert c ≤ pieceMaxR D cert c / pieceMinR D cert c :=
    div_le_div_of_nonneg_right ((auxr_le_auxR D cert v).trans (le_pieceMaxR D cert hvC))
      (le_of_lt hmin_pos)
  have hlog_le : Real.logb 2 (auxr D cert v / pieceMinR D cert c) ≤
      Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (auxr_pos_of_ne_root D cert hv) hmin_pos) hdiv_le
  have hfl := Nat.floor_mono hlog_le
  change Nat.floor (Real.logb 2 (auxr D cert v / pieceMinR D cert c)) + 2 <
    Nat.floor (Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c)) + 12
  omega

theorem uIdx_lt_gridLen {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    uIdx D cert v < gridLen D cert (graphPieceRep D cert v) := by
  set c := graphPieceRep D cert v
  have hc : c ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
  have hvC := mem_graphPieceOf_rep D cert v
  have hmin_pos := pieceMinR_pos D cert hc
  have hdiv_le : auxR D cert v / pieceMinR D cert c ≤ pieceMaxR D cert c / pieceMinR D cert c :=
    div_le_div_of_nonneg_right (le_pieceMaxR D cert hvC) (le_of_lt hmin_pos)
  have hlog_le : Real.logb 2 (auxR D cert v / pieceMinR D cert c) ≤
      Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (auxR_pos_of_ne_root D cert hv) hmin_pos) hdiv_le
  have hfl := Nat.floor_mono hlog_le
  change Nat.floor (Real.logb 2 (auxR D cert v / pieceMinR D cert c)) + 8 <
    Nat.floor (Real.logb 2 (pieceMaxR D cert c / pieceMinR D cert c)) + 12
  omega

/-- **Lemma 7.3 (`lem:span`), Width bracket**:
For every non-root `v`, `32 * q_v ≤ r_v < 64 * q_v`. -/
theorem qVal_bounds {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    32 * qVal D cert v ≤ auxr D cert v ∧ auxr D cert v < 64 * qVal D cert v := by
  set c := graphPieceRep D cert v
  have hc : c ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
  have hvC := mem_graphPieceOf_rep D cert v
  have hmin_pos := pieceMinR_pos D cert hc
  set ratio := auxr D cert v / pieceMinR D cert c
  have hratio_ge1 : 1 ≤ ratio := (one_le_div hmin_pos).mpr (pieceMinR_le D cert hvC)
  have hratio_pos : 0 < ratio := by linarith
  set m := Nat.floor (Real.logb 2 ratio)
  have hlog_nn : 0 ≤ Real.logb 2 ratio := Real.logb_nonneg (by norm_num) hratio_ge1
  have hm_le : (2 : ℝ) ^ m ≤ ratio := pow_two_le_of_le_logb hratio_pos (Nat.floor_le hlog_nn)
  have hlt_m1 : ratio < (2 : ℝ) ^ (m + 1) := by
    apply lt_pow_two_of_logb_lt hratio_pos
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 ratio)
  have hq_eq : qVal D cert v = (2 : ℝ) ^ m * pieceMinR D cert c / 32 := by
    unfold qVal gridVal gridOrigin qIdx
    change (2 : ℝ) ^ (m + 2) * (pieceMinR D cert c / 128) = _
    rw [pow_add]; ring
  have h1 : (2 : ℝ) ^ m * pieceMinR D cert c ≤ auxr D cert v := (le_div_iff₀ hmin_pos).mp hm_le
  have h2 : auxr D cert v < (2 : ℝ) ^ (m + 1) * pieceMinR D cert c := (div_lt_iff₀ hmin_pos).mp hlt_m1
  rw [hq_eq, pow_succ] at *
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 7.3 (`lem:span`), Upper-marker bracket**:
For every non-root `v`, `R_v < U_v^+ ≤ 2 * R_v` and `U_v^+` is the first grid point strictly above `R_v`. -/
theorem uVal_bounds {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    auxR D cert v < uVal D cert v ∧ uVal D cert v ≤ 2 * auxR D cert v ∧
      gridVal D cert (graphPieceRep D cert v) (uIdx D cert v - 1) ≤ auxR D cert v := by
  set c := graphPieceRep D cert v
  have hc : c ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
  have hvC := mem_graphPieceOf_rep D cert v
  have hmin_pos := pieceMinR_pos D cert hc
  set ratio := auxR D cert v / pieceMinR D cert c
  have hratio_ge1 : 1 ≤ ratio :=
    (one_le_div hmin_pos).mpr ((pieceMinR_le D cert hvC).trans (auxr_le_auxR D cert v))
  have hratio_pos : 0 < ratio := by linarith
  set s := Nat.floor (Real.logb 2 ratio)
  have hlog_nn : 0 ≤ Real.logb 2 ratio := Real.logb_nonneg (by norm_num) hratio_ge1
  have hs_le : (2 : ℝ) ^ s ≤ ratio := pow_two_le_of_le_logb hratio_pos (Nat.floor_le hlog_nn)
  have hlt_s1 : ratio < (2 : ℝ) ^ (s + 1) := by
    apply lt_pow_two_of_logb_lt hratio_pos
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 ratio)
  have hu_eq : uVal D cert v = (2 : ℝ) ^ (s + 1) * pieceMinR D cert c := by
    unfold uVal gridVal gridOrigin uIdx
    change (2 : ℝ) ^ (s + 8) * (pieceMinR D cert c / 128) = _
    rw [pow_add, pow_succ]; ring
  have hprev_eq : gridVal D cert c (uIdx D cert v - 1) = (2 : ℝ) ^ s * pieceMinR D cert c := by
    unfold gridVal gridOrigin uIdx
    have hsub : s + 8 - 1 = s + 7 := by omega
    change (2 : ℝ) ^ (s + 8 - 1) * (pieceMinR D cert c / 128) = _
    rw [hsub, pow_add]; ring
  have h1 : (2 : ℝ) ^ s * pieceMinR D cert c ≤ auxR D cert v := (le_div_iff₀ hmin_pos).mp hs_le
  have h2 : auxR D cert v < (2 : ℝ) ^ (s + 1) * pieceMinR D cert c := (div_lt_iff₀ hmin_pos).mp hlt_s1
  rw [hu_eq, hprev_eq, pow_succ] at *
  exact ⟨h2, by linarith, h1⟩

theorem qIdx_add_five_lt_uIdx {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    qIdx D cert v + 5 < uIdx D cert v := by
  set c := graphPieceRep D cert v
  have hc : c ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
  have hmin_pos := pieceMinR_pos D cert hc
  have hdiv : auxr D cert v / pieceMinR D cert c ≤ auxR D cert v / pieceMinR D cert c :=
    div_le_div_of_nonneg_right (auxr_le_auxR D cert v) (le_of_lt hmin_pos)
  have hlog : Real.logb 2 (auxr D cert v / pieceMinR D cert c) ≤
      Real.logb 2 (auxR D cert v / pieceMinR D cert c) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (auxr_pos_of_ne_root D cert hv) hmin_pos) hdiv
  have hfl := Nat.floor_mono hlog
  change Nat.floor (Real.logb 2 (auxr D cert v / pieceMinR D cert c)) + 2 + 5 <
    Nat.floor (Real.logb 2 (auxR D cert v / pieceMinR D cert c)) + 8
  omega

/-- **Finger-Search Jump Bound (Lemma 7.3)**:
Across any overlapping pair `(u, v)` in the same graph piece `C`, `|qIdx u - qIdx v|` and
`uIdx v - qIdx v` are both bounded by `Nat.clog 2 (16 * D.h + 2) + 8`, so binary searching
from a neighbor's finger takes `O(1 + log log(b + 4))` operations per vertex. -/
theorem finger_jump_bounds {u v : Fin (auxGraph D cert).n}
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hsame : graphPieceRep D cert u = graphPieceRep D cert v)
    (hov : rangesOverlap D cert u v) :
    qIdx D cert v ≤ qIdx D cert u + (Nat.clog 2 (16 * D.h + 2) + 2) ∧
    qIdx D cert u ≤ qIdx D cert v + (Nat.clog 2 (16 * D.h + 2) + 2) ∧
    uIdx D cert v ≤ qIdx D cert v + (Nat.clog 2 (16 * D.h + 2) + 8) := by
  set c := graphPieceRep D cert u
  have hc : c ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hu (graphPieceRep_mem D cert u)
  have hmin_pos := pieceMinR_pos D cert hc
  set K := Nat.clog 2 (16 * D.h + 2)
  have h16h_le : (16 * (D.h : ℝ)) ≤ (2 : ℝ) ^ K := by
    have hnat : 16 * D.h ≤ 2 ^ K := le_trans (by omega) (Nat.le_pow_clog (by norm_num) (16 * D.h + 2))
    exact_mod_cast hnat
  have hstep : ∀ (x y : Fin (auxGraph D cert).n), x ≠ auxRoot D cert → y ≠ auxRoot D cert →
      graphPieceRep D cert x = c → graphPieceRep D cert y = c →
      rangesOverlap D cert x y → qIdx D cert y ≤ qIdx D cert x + (K + 2) := by
    intro x y hx hy hxc hyc hxy
    have hry : auxr D cert y ≤ (2 : ℝ) ^ K * auxr D cert x := by
      calc auxr D cert y ≤ 16 * auxR D cert x := hxy.1
        _ ≤ 16 * ((D.h : ℝ) * auxr D cert x) :=
            mul_le_mul_of_nonneg_left (auxR_le_h_mul_auxr D cert x) (by norm_num)
        _ = (16 * (D.h : ℝ)) * auxr D cert x := by ring
        _ ≤ (2 : ℝ) ^ K * auxr D cert x :=
            mul_le_mul_of_nonneg_right h16h_le (auxr_nonneg D cert x)
    have hdiv : auxr D cert y / pieceMinR D cert c ≤
        (2 : ℝ) ^ K * (auxr D cert x / pieceMinR D cert c) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hry (le_of_lt hmin_pos)
    have hlog : Real.logb 2 (auxr D cert y / pieceMinR D cert c) ≤
        (K : ℝ) + Real.logb 2 (auxr D cert x / pieceMinR D cert c) := by
      calc Real.logb 2 (auxr D cert y / pieceMinR D cert c)
          ≤ Real.logb 2 ((2 : ℝ) ^ K * (auxr D cert x / pieceMinR D cert c)) :=
            Real.logb_le_logb_of_le (by norm_num) (div_pos (auxr_pos_of_ne_root D cert hy) hmin_pos) hdiv
        _ = Real.logb 2 ((2 : ℝ) ^ K) + Real.logb 2 (auxr D cert x / pieceMinR D cert c) :=
            Real.logb_mul (by positivity) (ne_of_gt (div_pos (auxr_pos_of_ne_root D cert hx) hmin_pos))
        _ = (K : ℝ) + Real.logb 2 (auxr D cert x / pieceMinR D cert c) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hfl_x := Nat.lt_floor_add_one (Real.logb 2 (auxr D cert x / pieceMinR D cert c))
    have hfl_y : (Nat.floor (Real.logb 2 (auxr D cert y / pieceMinR D cert c)) : ℕ) ≤
        Nat.floor (Real.logb 2 (auxr D cert x / pieceMinR D cert c)) + K + 1 := by
      have hnn : 0 ≤ Real.logb 2 (auxr D cert y / pieceMinR D cert c) := by
        apply Real.logb_nonneg (by norm_num)
        exact (one_le_div hmin_pos).mpr (pieceMinR_le D cert (hyc ▸ mem_graphPieceOf_rep D cert y))
      have hlt : ((Nat.floor (Real.logb 2 (auxr D cert y / pieceMinR D cert c)) : ℕ) : ℝ) <
          ((Nat.floor (Real.logb 2 (auxr D cert x / pieceMinR D cert c)) + K + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.floor_le hnn]
      exact Nat.le_of_lt (by exact_mod_cast hlt)
    unfold qIdx; rw [hxc, hyc]; omega
  refine ⟨hstep u v hu hv rfl hsame.symm hov,
    hstep v u hv hu hsame.symm rfl (rangesOverlap_symm D cert hov), ?_⟩
  have hRv : auxR D cert v ≤ (2 : ℝ) ^ K * auxr D cert v := by
    have hh_le : (D.h : ℝ) ≤ (2 : ℝ) ^ K := by linarith [show (0 : ℝ) ≤ (D.h : ℝ) from Nat.cast_nonneg _]
    exact (auxR_le_h_mul_auxr D cert v).trans (mul_le_mul_of_nonneg_right hh_le (auxr_nonneg D cert v))
  have hvc : graphPieceRep D cert v = c := hsame.symm
  have hdiv : auxR D cert v / pieceMinR D cert c ≤
      (2 : ℝ) ^ K * (auxr D cert v / pieceMinR D cert c) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hRv (le_of_lt hmin_pos)
  have hlog : Real.logb 2 (auxR D cert v / pieceMinR D cert c) ≤
      (K : ℝ) + Real.logb 2 (auxr D cert v / pieceMinR D cert c) := by
    calc Real.logb 2 (auxR D cert v / pieceMinR D cert c)
        ≤ Real.logb 2 ((2 : ℝ) ^ K * (auxr D cert v / pieceMinR D cert c)) :=
          Real.logb_le_logb_of_le (by norm_num) (div_pos (auxR_pos_of_ne_root D cert hv) hmin_pos) hdiv
      _ = Real.logb 2 ((2 : ℝ) ^ K) + Real.logb 2 (auxr D cert v / pieceMinR D cert c) :=
          Real.logb_mul (by positivity) (ne_of_gt (div_pos (auxr_pos_of_ne_root D cert hv) hmin_pos))
      _ = (K : ℝ) + Real.logb 2 (auxr D cert v / pieceMinR D cert c) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hfl_r := Nat.lt_floor_add_one (Real.logb 2 (auxr D cert v / pieceMinR D cert c))
  have hfl_R : (Nat.floor (Real.logb 2 (auxR D cert v / pieceMinR D cert c)) : ℕ) ≤
      Nat.floor (Real.logb 2 (auxr D cert v / pieceMinR D cert c)) + K + 1 := by
    have hnn : 0 ≤ Real.logb 2 (auxR D cert v / pieceMinR D cert c) := by
      apply Real.logb_nonneg (by norm_num)
      exact (one_le_div hmin_pos).mpr
        ((pieceMinR_le D cert (hvc ▸ mem_graphPieceOf_rep D cert v)).trans (auxr_le_auxR D cert v))
    have hlt : ((Nat.floor (Real.logb 2 (auxR D cert v / pieceMinR D cert c)) : ℕ) : ℝ) <
        ((Nat.floor (Real.logb 2 (auxr D cert v / pieceMinR D cert c)) + K + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.floor_le hnn]
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  unfold uIdx qIdx; rw [hvc]; omega

end LemmaSpan

end SSSP.Auxiliary
