import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Primitives.SearchSelect
import SSSP.Local.OwnerDecomposition
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The Radial State Representation and Local State Graph (Section 5.2: Definition 5.4, Lemmas 5.5–5.7)

Formalizes:
1. **Definition 5.4 (`RadialParams`, `StateVertex`, `ArcKind`, `HasArc`, `StateWalk`)**:
   Generic radial state representation parameterized by any `PosGraph G`, nonnegative vertex
   coordinate `coord : Fin G.n → ℝ` vanishing exactly on `pivots`, power-of-two adjacent-shell
   ratio `K = 2 ^ logK ≥ 2`, and radial/macro edge classification `isMacro` with no radial
   edge between two zero-coordinate vertices. Reusable for both the local scale (`coord = r_v`,
   Section 5) and the outer scale (`coord = J_v`, Section 8).
2. Size bounds (`≤ 4 * G.n` states, `≤ 8 * G.m + 2 * G.n` directed arcs), exact physical walk
   projection (`StateWalk.project` with equal length, hence no underestimates), and acyclicity
   of the macro-free block quotient (`blockQuotient_isDAG`).
3. **Generic Geodesic-Lifting Theorem (`radial_geodesic_lift`)**: any physical walk whose
   maximal radial segments satisfy the `K`-oscillation prefix/suffix bounds around a
   minimum-coordinate vertex lifts to an equal-length state walk from the native inward copy.
4. **Local Instantiation (`N > 2 * (L N)^4`)**: local macro test `w ≤ N^3 * σ` on intercell
   edges, `K = 2 ^ Nat.clog 2 (8 * h)`, local radial edge bound `w e ≤ 3 * h * max r_x r_y`,
   **Lemma 5.5 (`lem:nopeak`)**, **Lemma 5.6 (`lem:coarsepeak`)**, **Lemma 5.7 (`lem:lift`)**,
   and constructive `buildLocalStateGraph` in `Comp` costing `O(m + N * log K)` ops.
-/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives

/-! ## Section 1: Generic Radial State Representation (Definition 5.4) -/

/-- Parameters specifying a radial state representation (Definition 5.4) on a positive
connected graph `G`. Used with `coord = r_v` locally (Section 5) and `coord = J_v`
at the outer scale (Section 8). -/
structure RadialParams (G : PosGraph) where
  coord : Fin G.n → ℝ
  coord_nonneg : ∀ v, 0 ≤ coord v
  pivots : Finset (Fin G.n)
  coord_eq_zero_iff : ∀ v, coord v = 0 ↔ v ∈ pivots
  logK : ℕ
  logK_pos : 1 ≤ logK
  isMacro : Fin G.m → Bool
  no_pivot_radial : ∀ e : Fin G.m, isMacro e = false → ¬ (G.u e ∈ pivots ∧ G.v e ∈ pivots)

namespace RadialParams

variable {G : PosGraph} (P : RadialParams G)

/-- Adjacent-shell ratio `K = 2 ^ logK ≥ 2`. -/
def K : ℕ := 2 ^ P.logK

theorem K_ge_two : 2 ≤ P.K := by
  unfold K
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ P.logK := Nat.pow_le_pow_right (by norm_num) P.logK_pos

theorem K_pos : 0 < P.K := by have := P.K_ge_two; omega

theorem K_real_ge_two : (2 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast P.K_ge_two

theorem K_real_pos : (0 : ℝ) < (P.K : ℝ) := by linarith [P.K_real_ge_two]

theorem coord_pos_iff (v : Fin G.n) : 0 < P.coord v ↔ v ∉ P.pivots := by
  constructor
  · intro hpos hv; rw [(P.coord_eq_zero_iff v).mpr hv] at hpos; linarith
  · intro hnot
    rcases lt_or_eq_of_le (P.coord_nonneg v) with h | h
    · exact h
    · exact absurd ((P.coord_eq_zero_iff v).mp h.symm) hnot

/-! ### Edge Classification and Near Components -/

/-- A radial edge whose endpoints both have positive coordinate differing by at most `K^2`. -/
noncomputable def isNearRadial (e : Fin G.m) : Bool := by
  classical
  exact decide (P.isMacro e = false ∧ 0 < P.coord (G.u e) ∧ 0 < P.coord (G.v e) ∧
    P.coord (G.u e) ≤ (P.K : ℝ) ^ 2 * P.coord (G.v e) ∧
    P.coord (G.v e) ≤ (P.K : ℝ) ^ 2 * P.coord (G.u e))

/-- A radial edge whose endpoints both have positive coordinate differing by more than `K^2`. -/
noncomputable def isFarPosRadial (e : Fin G.m) : Bool := by
  classical
  exact decide (P.isMacro e = false ∧ 0 < P.coord (G.u e) ∧ 0 < P.coord (G.v e) ∧
    P.isNearRadial e = false)

/-- A radial edge incident to a pivot (and hence, by `no_pivot_radial`, to one positive vertex). -/
noncomputable def isPivotRadial (e : Fin G.m) : Bool := by
  classical
  exact decide (P.isMacro e = false ∧ (G.u e ∈ P.pivots ∨ G.v e ∈ P.pivots))

theorem isNearRadial_iff (e : Fin G.m) :
    P.isNearRadial e = true ↔
      P.isMacro e = false ∧ 0 < P.coord (G.u e) ∧ 0 < P.coord (G.v e) ∧
      P.coord (G.u e) ≤ (P.K : ℝ) ^ 2 * P.coord (G.v e) ∧
      P.coord (G.v e) ≤ (P.K : ℝ) ^ 2 * P.coord (G.u e) := by
  classical
  simp [isNearRadial]

theorem isFarPosRadial_iff (e : Fin G.m) :
    P.isFarPosRadial e = true ↔
      P.isMacro e = false ∧ 0 < P.coord (G.u e) ∧ 0 < P.coord (G.v e) ∧
      ((P.K : ℝ) ^ 2 * P.coord (G.v e) < P.coord (G.u e) ∨
       (P.K : ℝ) ^ 2 * P.coord (G.u e) < P.coord (G.v e)) := by
  classical
  simp only [isFarPosRadial, decide_eq_true_eq]
  rw [show (P.isNearRadial e = false) ↔ ¬ (P.isNearRadial e = true) from Bool.eq_false_iff,
    P.isNearRadial_iff e]
  constructor
  · rintro ⟨hm, hu, hv, hnot⟩
    refine ⟨hm, hu, hv, ?_⟩
    by_contra hle
    push Not at hle
    exact hnot ⟨hm, hu, hv, hle.1, hle.2⟩
  · rintro ⟨hm, hu, hv, hgt | hgt⟩
    · exact ⟨hm, hu, hv, fun h => by linarith [h.2.2.2.1]⟩
    · exact ⟨hm, hu, hv, fun h => by linarith [h.2.2.2.2]⟩

theorem isPivotRadial_iff (e : Fin G.m) :
    P.isPivotRadial e = true ↔
      P.isMacro e = false ∧ (G.u e ∈ P.pivots ∨ G.v e ∈ P.pivots) := by
  classical
  simp [isPivotRadial]

/-- Set of all near radial edges. -/
noncomputable def nearEdgeSet : Finset (Fin G.m) := by
  classical
  exact Finset.univ.filter fun e => P.isNearRadial e = true

/-- Near radial connected component of vertex `v`. -/
noncomputable def nearComp (v : Fin G.n) : Finset (Fin G.n) := by
  classical
  exact Finset.univ.filter fun u => ReachableIn G.toMultigraph P.nearEdgeSet v u

theorem mem_nearComp_self (v : Fin G.n) : v ∈ P.nearComp v := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, reachableIn_refl _ v⟩

theorem nearComp_eq_of_reachable {x y : Fin G.n}
    (hr : ReachableIn G.toMultigraph P.nearEdgeSet x y) :
    P.nearComp x = P.nearComp y := by
  classical
  ext u
  simp only [nearComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => reachableIn_trans (reachableIn_symm hr) hx, fun hy => reachableIn_trans hr hy⟩

theorem nearComp_pos_of_pos {v u : Fin G.n} (hv : 0 < P.coord v) (hu : u ∈ P.nearComp v) :
    0 < P.coord u := by
  classical
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
  clear hu
  induction p with
  | nil _ => exact hv
  | cons e hstep rest ih =>
    rename_i a₀ b₀ c₀
    have he := (P.isNearRadial_iff e).mp (Finset.mem_filter.mp hp.1).2
    have hb : 0 < P.coord b₀ := by
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he.2.2.1
      · exact he.2.1
    exact ih hb hp.2

/-- Minimum coordinate `a > 0` in the near connected component of `v` (and `0` at pivots). -/
noncomputable def compAnchor (v : Fin G.n) : ℝ := by
  classical
  exact if _hv : 0 < P.coord v then
    ((P.nearComp v).image P.coord).min' (Finset.Nonempty.image ⟨v, P.mem_nearComp_self v⟩ _)
  else 0

theorem compAnchor_pos {v : Fin G.n} (hv : 0 < P.coord v) : 0 < P.compAnchor v := by
  classical
  unfold compAnchor
  simp only [hv, ↓reduceDIte]
  have hmem := Finset.min'_mem ((P.nearComp v).image P.coord)
    (Finset.Nonempty.image ⟨v, P.mem_nearComp_self v⟩ _)
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
  rw [← heq]
  exact P.nearComp_pos_of_pos hv hu

theorem compAnchor_le_coord {v : Fin G.n} (hv : 0 < P.coord v) : P.compAnchor v ≤ P.coord v := by
  classical
  unfold compAnchor
  simp only [hv, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (P.mem_nearComp_self v))

theorem compAnchor_eq_of_nearEdge {x y : Fin G.n} {e : Fin G.m}
    (he : P.isNearRadial e = true) (hstep : G.toMultigraph.EdgeStep x y e) :
    P.compAnchor x = P.compAnchor y := by
  classical
  have hne := (P.isNearRadial_iff e).mp he
  have hx : 0 < P.coord x := by rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne.2.1; exact hne.2.2.1
  have hy : 0 < P.coord y := by rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne.2.2.1; exact hne.2.1
  have hr : ReachableIn G.toMultigraph P.nearEdgeSet x y :=
    reachableIn_of_edge (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩) hstep
  have hcomp := P.nearComp_eq_of_reachable hr
  unfold compAnchor
  simp only [hx, hy, ↓reduceDIte, hcomp]

/-! ### Native Shell Index `i(v)` -/

theorem exists_shell_index {v : Fin G.n} (hv : 0 < P.coord v) :
    ∃ i : ℕ, P.coord v < P.compAnchor v * (P.K : ℝ) ^ (i + 1) := by
  have ha : 0 < P.compAnchor v := P.compAnchor_pos hv
  have h2 : (2 : ℝ) ≤ (P.K : ℝ) := P.K_real_ge_two
  obtain ⟨n, hn⟩ := exists_nat_gt (P.coord v / P.compAnchor v)
  refine ⟨n, ?_⟩
  have hpow : (n : ℝ) < (P.K : ℝ) ^ (n + 1) := by
    have hnat : n < 2 ^ (n + 1) := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h1 : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by exact_mod_cast hnat
    have h2' : (2 : ℝ) ^ (n + 1) ≤ (P.K : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by norm_num) h2 _
    linarith
  have hdiv : P.coord v / P.compAnchor v < (P.K : ℝ) ^ (n + 1) := lt_trans hn hpow
  rw [mul_comm]
  exact (div_lt_iff₀ ha).mp hdiv

/-- Native shell index `i(v)` satisfying `a * K^{i(v)} ≤ coord v < a * K^{i(v) + 1}` for
every positive-coordinate vertex `v` (and `0` at pivots). -/
noncomputable def nativeShell (v : Fin G.n) : ℕ := by
  classical
  exact if hv : 0 < P.coord v then Nat.find (P.exists_shell_index hv) else 0

theorem nativeShell_spec {v : Fin G.n} (hv : 0 < P.coord v) :
    P.compAnchor v * (P.K : ℝ) ^ (P.nativeShell v) ≤ P.coord v ∧
    P.coord v < P.compAnchor v * (P.K : ℝ) ^ (P.nativeShell v + 1) := by
  classical
  unfold nativeShell
  simp only [hv, ↓reduceDIte]
  set i := Nat.find (P.exists_shell_index hv)
  refine ⟨?_, Nat.find_spec (P.exists_shell_index hv)⟩
  cases hi : i with
  | zero =>
    simp only [pow_zero, mul_one]
    exact P.compAnchor_le_coord hv
  | succ j =>
    have hnot : ¬ (P.coord v < P.compAnchor v * (P.K : ℝ) ^ (j + 1)) :=
      Nat.find_min (P.exists_shell_index hv) (by omega : j < i)
    linarith

theorem nativeShell_unique {v : Fin G.n} (hv : 0 < P.coord v) {j : ℕ}
    (hlo : P.compAnchor v * (P.K : ℝ) ^ j ≤ P.coord v)
    (hhi : P.coord v < P.compAnchor v * (P.K : ℝ) ^ (j + 1)) :
    P.nativeShell v = j := by
  have ⟨hs_lo, hs_hi⟩ := P.nativeShell_spec hv
  have ha : 0 < P.compAnchor v := P.compAnchor_pos hv
  have hK : (1 : ℝ) < (P.K : ℝ) := by linarith [P.K_real_ge_two]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (P.K : ℝ) ^ (P.nativeShell v + 1) ≤ (P.K : ℝ) ^ j :=
      pow_le_pow_right₀ (le_of_lt hK) (by omega)
    have : P.compAnchor v * (P.K : ℝ) ^ (P.nativeShell v + 1) ≤ P.compAnchor v * (P.K : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt ha)
    linarith
  · have hpow : (P.K : ℝ) ^ (j + 1) ≤ (P.K : ℝ) ^ (P.nativeShell v) :=
      pow_le_pow_right₀ (le_of_lt hK) (by omega)
    have : P.compAnchor v * (P.K : ℝ) ^ (j + 1) ≤ P.compAnchor v * (P.K : ℝ) ^ (P.nativeShell v) :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt ha)
    linarith

/-- Adjacent native shell indices along a near radial edge differ by at most 2. -/
theorem near_edge_shell_diff_le_two {x y : Fin G.n} {e : Fin G.m}
    (he : P.isNearRadial e = true) (hstep : G.toMultigraph.EdgeStep x y e) :
    P.nativeShell x ≤ P.nativeShell y + 2 ∧ P.nativeShell y ≤ P.nativeShell x + 2 := by
  have hne := (P.isNearRadial_iff e).mp he
  have hanc := P.compAnchor_eq_of_nearEdge he hstep
  have hxy : 0 < P.coord x ∧ 0 < P.coord y ∧
      P.coord x ≤ (P.K : ℝ) ^ 2 * P.coord y ∧ P.coord y ≤ (P.K : ℝ) ^ 2 * P.coord x := by
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
    · exact ⟨hne.2.2.1, hne.2.1, hne.2.2.2.2, hne.2.2.2.1⟩
  have ⟨hx_lo, hx_hi⟩ := P.nativeShell_spec hxy.1
  have ⟨hy_lo, hy_hi⟩ := P.nativeShell_spec hxy.2.1
  have ha : 0 < P.compAnchor y := P.compAnchor_pos hxy.2.1
  have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := by linarith [P.K_real_ge_two]
  have hKpos : (0 : ℝ) < (P.K : ℝ) := P.K_real_pos
  constructor
  · by_contra hgt
    push Not at hgt
    have hpow : (P.K : ℝ) ^ (P.nativeShell y + 3) ≤ (P.K : ℝ) ^ (P.nativeShell x) :=
      pow_le_pow_right₀ hK1 (by omega)
    have h1 : P.compAnchor y * (P.K : ℝ) ^ (P.nativeShell y + 3) ≤ P.coord x := by
      rw [← hanc]
      exact (mul_le_mul_of_nonneg_left hpow (le_of_lt (hanc ▸ ha))).trans hx_lo
    have h2 : P.compAnchor y * (P.K : ℝ) ^ (P.nativeShell y + 3) =
        (P.K : ℝ) ^ 2 * (P.compAnchor y * (P.K : ℝ) ^ (P.nativeShell y + 1)) := by
      rw [show P.nativeShell y + 3 = (P.nativeShell y + 1) + 2 by omega, pow_add]; ring
    have h3 : (P.K : ℝ) ^ 2 * P.coord y < (P.K : ℝ) ^ 2 * (P.compAnchor y * (P.K : ℝ) ^ (P.nativeShell y + 1)) :=
      mul_lt_mul_of_pos_left hy_hi (sq_pos_of_pos hKpos)
    linarith
  · by_contra hgt
    push Not at hgt
    have hpow : (P.K : ℝ) ^ (P.nativeShell x + 3) ≤ (P.K : ℝ) ^ (P.nativeShell y) :=
      pow_le_pow_right₀ hK1 (by omega)
    have h1 : P.compAnchor x * (P.K : ℝ) ^ (P.nativeShell x + 3) ≤ P.coord y := by
      rw [hanc]
      exact (mul_le_mul_of_nonneg_left hpow (le_of_lt ha)).trans hy_lo
    have h2 : P.compAnchor x * (P.K : ℝ) ^ (P.nativeShell x + 3) =
        (P.K : ℝ) ^ 2 * (P.compAnchor x * (P.K : ℝ) ^ (P.nativeShell x + 1)) := by
      rw [show P.nativeShell x + 3 = (P.nativeShell x + 1) + 2 by omega, pow_add]; ring
    have h3 : (P.K : ℝ) ^ 2 * P.coord x < (P.K : ℝ) ^ 2 * (P.compAnchor x * (P.K : ℝ) ^ (P.nativeShell x + 1)) :=
      mul_lt_mul_of_pos_left hx_hi (sq_pos_of_pos hKpos)
    linarith

/-! ### Two-Shell State Copies -/

/-- The four possible copies of a physical vertex in the radial state representation. -/
inductive CopyKind where
  | inNative
  | inLower
  | outNative
  | outUpper
  deriving DecidableEq, Repr

instance : Fintype CopyKind where
  elems := {.inNative, .inLower, .outNative, .outUpper}
  complete := fun x => by cases x <;> simp

theorem card_copyKind : Fintype.card CopyKind = 4 := by decide

def CopyKind.isInward : CopyKind → Bool
  | .inNative => true
  | .inLower => true
  | .outNative => false
  | .outUpper => false

def CopyKind.isOutward : CopyKind → Bool
  | .inNative => false
  | .inLower => false
  | .outNative => true
  | .outUpper => true

/-- Validity of a copy kind for vertex `v`:
pivots have only `inNative` and `outNative`; positive vertices have `inNative`, `outNative`,
`outUpper`, and (when `1 ≤ nativeShell v`) `inLower`. -/
noncomputable def isValidCopy (v : Fin G.n) : CopyKind → Bool
  | .inNative => true
  | .inLower => by classical exact decide (0 < P.coord v ∧ 1 ≤ P.nativeShell v)
  | .outNative => true
  | .outUpper => by classical exact decide (0 < P.coord v)

/-- A valid state vertex `(v, kind)` of the radial state representation. -/
abbrev StateVertex (P : RadialParams G) :=
  { p : Fin G.n × CopyKind // P.isValidCopy p.1 p.2 = true }

noncomputable instance : Fintype (StateVertex P) := by
  classical exact Subtype.fintype _

/-- Physical vertex projected from a state vertex. -/
def statePhys (z : StateVertex P) : Fin G.n := z.1.1

/-- Copy kind of a state vertex. -/
def stateKind (z : StateVertex P) : CopyKind := z.1.2

def stateIsInward (z : StateVertex P) : Bool := z.1.2.isInward

def stateIsOutward (z : StateVertex P) : Bool := z.1.2.isOutward

/-- Distinguished native inward entry copy of physical vertex `v`. -/
def inNativeState (v : Fin G.n) : StateVertex P := ⟨(v, .inNative), rfl⟩

/-- Distinguished native outward copy of physical vertex `v`. -/
def outNativeState (v : Fin G.n) : StateVertex P := ⟨(v, .outNative), rfl⟩

/-- Secondary inward copy at shell `nativeShell v - 1` (when valid). -/
noncomputable def inLowerState (v : Fin G.n) (hv : 0 < P.coord v) (h1 : 1 ≤ P.nativeShell v) :
    StateVertex P :=
  ⟨(v, .inLower), by classical simp [isValidCopy, hv, h1]⟩

/-- Secondary outward copy at shell `nativeShell v + 1` (when valid). -/
noncomputable def outUpperState (v : Fin G.n) (hv : 0 < P.coord v) : StateVertex P :=
  ⟨(v, .outUpper), by classical simp [isValidCopy, hv]⟩

/-- Shell index `j` of a state copy (for positive-coordinate vertices). -/
noncomputable def stateShell (z : StateVertex P) : ℕ :=
  match z.1.2 with
  | .inNative => P.nativeShell z.1.1
  | .inLower => P.nativeShell z.1.1 - 1
  | .outNative => P.nativeShell z.1.1
  | .outUpper => P.nativeShell z.1.1 + 1

/-- Numerical shell bottom `a * K^j` of a state copy (positive at non-pivot states). -/
noncomputable def stateBottom (z : StateVertex P) : ℝ :=
  P.compAnchor z.1.1 * (P.K : ℝ) ^ (P.stateShell z)

/-- Number of states is `≤ 4 * G.n` (`O(N)`). -/
theorem card_stateVertex_le : Fintype.card (StateVertex P) ≤ 4 * G.n := by
  classical
  calc Fintype.card (StateVertex P)
      ≤ Fintype.card (Fin G.n × CopyKind) := Fintype.card_subtype_le _
    _ = G.n * 4 := by rw [Fintype.card_prod, Fintype.card_fin, card_copyKind]
    _ = 4 * G.n := by ring

theorem stateBottom_pos {z : StateVertex P} (hz : 0 < P.coord (P.statePhys z)) :
    0 < P.stateBottom z :=
  mul_pos (P.compAnchor_pos hz) (pow_pos P.K_real_pos _)

/-- Positive inward state bounds: `bottom ≤ coord < K^2 * bottom`. -/
theorem inward_state_bounds {z : StateVertex P} (hz : 0 < P.coord (P.statePhys z))
    (hin : P.stateIsInward z = true) :
    P.stateBottom z ≤ P.coord (P.statePhys z) ∧
    P.coord (P.statePhys z) < (P.K : ℝ) ^ 2 * P.stateBottom z := by
  have ⟨hlo, hhi⟩ := P.nativeShell_spec hz
  have ha : 0 < P.compAnchor (P.statePhys z) := P.compAnchor_pos hz
  have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
  have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := by linarith [P.K_real_ge_two]
  cases hk : z.1.2 with
  | outNative => simp [stateIsInward, hk, CopyKind.isInward] at hin
  | outUpper => simp [stateIsInward, hk, CopyKind.isInward] at hin
  | inNative =>
    simp only [stateBottom, stateShell, statePhys, hk] at hlo hhi ⊢
    refine ⟨hlo, lt_of_lt_of_le hhi ?_⟩
    have hle : (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1) ≤ (P.K : ℝ) ^ 2 * (P.K : ℝ) ^ (P.nativeShell z.1.1) := by
      have hK2 : (P.K : ℝ) ≤ (P.K : ℝ) ^ 2 := by nlinarith [hK1]
      calc (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1)
          = (P.K : ℝ) * (P.K : ℝ) ^ (P.nativeShell z.1.1) := by rw [pow_succ]; ring
        _ ≤ (P.K : ℝ) ^ 2 * (P.K : ℝ) ^ (P.nativeShell z.1.1) :=
            mul_le_mul_of_nonneg_right hK2 (pow_nonneg (le_of_lt hKpos) _)
    calc P.compAnchor z.1.1 * (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1)
        ≤ P.compAnchor z.1.1 * ((P.K : ℝ) ^ 2 * (P.K : ℝ) ^ (P.nativeShell z.1.1)) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt ha)
      _ = (P.K : ℝ) ^ 2 * (P.compAnchor z.1.1 * (P.K : ℝ) ^ (P.nativeShell z.1.1)) := by ring
  | inLower =>
    have hv := z.2
    rw [hk] at hv
    have h1 : 1 ≤ P.nativeShell z.1.1 := by
      classical simp [isValidCopy] at hv; exact hv.2
    simp only [stateBottom, stateShell, statePhys, hk] at hlo hhi ⊢
    have hpow_le : (P.K : ℝ) ^ (P.nativeShell z.1.1 - 1) ≤ (P.K : ℝ) ^ (P.nativeShell z.1.1) :=
      pow_le_pow_right₀ hK1 (by omega)
    refine ⟨(mul_le_mul_of_nonneg_left hpow_le (le_of_lt ha)).trans hlo, ?_⟩
    have heq : (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1) =
        (P.K : ℝ) ^ 2 * (P.K : ℝ) ^ (P.nativeShell z.1.1 - 1) := by
      rw [show P.nativeShell z.1.1 + 1 = (P.nativeShell z.1.1 - 1) + 2 by omega, pow_add]; ring
    rw [heq] at hhi
    linarith

/-- Positive outward state bounds: `bottom ≤ K * coord` and `coord < K * bottom`. -/
theorem outward_state_bounds {z : StateVertex P} (hz : 0 < P.coord (P.statePhys z))
    (hout : P.stateIsOutward z = true) :
    P.stateBottom z ≤ (P.K : ℝ) * P.coord (P.statePhys z) ∧
    P.coord (P.statePhys z) < (P.K : ℝ) * P.stateBottom z := by
  have ⟨hlo, hhi⟩ := P.nativeShell_spec hz
  have ha : 0 < P.compAnchor (P.statePhys z) := P.compAnchor_pos hz
  have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
  have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := by linarith [P.K_real_ge_two]
  cases hk : z.1.2 with
  | inNative => simp [stateIsOutward, hk, CopyKind.isOutward] at hout
  | inLower => simp [stateIsOutward, hk, CopyKind.isOutward] at hout
  | outNative =>
    simp only [stateBottom, stateShell, statePhys, hk] at hz hlo hhi ⊢
    refine ⟨?_, ?_⟩
    · have : P.coord z.1.1 ≤ (P.K : ℝ) * P.coord z.1.1 := by nlinarith
      linarith
    · rw [pow_succ] at hhi; linarith
  | outUpper =>
    simp only [stateBottom, stateShell, statePhys, hk] at hz hlo hhi ⊢
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      have : P.compAnchor z.1.1 * (P.K : ℝ) ^ (P.nativeShell z.1.1) * (P.K : ℝ) ≤
          P.coord z.1.1 * (P.K : ℝ) := mul_le_mul_of_nonneg_right hlo (le_of_lt hKpos)
      linarith
    · have hle : (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1) ≤ (P.K : ℝ) * (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1) := by
        nlinarith [pow_pos hKpos (P.nativeShell z.1.1 + 1)]
      have h1 : P.compAnchor z.1.1 * (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1) ≤
          (P.K : ℝ) * (P.compAnchor z.1.1 * (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1)) := by
        calc P.compAnchor z.1.1 * (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1)
            ≤ P.compAnchor z.1.1 * ((P.K : ℝ) * (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1)) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt ha)
          _ = (P.K : ℝ) * (P.compAnchor z.1.1 * (P.K : ℝ) ^ (P.nativeShell z.1.1 + 1)) := by ring
      linarith

/-! ### Directed State Arcs and Walks -/

/-- Classification of directed arcs in the radial state representation (Definition 5.4). -/
inductive ArcKind (m : ℕ) where
  | intrastate (e : Fin m)
  | nearTransfer (e : Fin m)
  | farTransfer (e : Fin m)
  | pivotRadial (e : Fin m)
  | phaseSwitch
  | macroReset (e : Fin m)
  deriving DecidableEq

/-- Physical length of a state arc (`0` for a phase switch, `G.w e` for an edge arc). -/
def arcLen (_P : RadialParams G) (k : ArcKind G.m) : ℝ :=
  match k with
  | .intrastate e => G.w e
  | .nearTransfer e => G.w e
  | .farTransfer e => G.w e
  | .pivotRadial e => G.w e
  | .phaseSwitch => 0
  | .macroReset e => G.w e

theorem arcLen_nonneg (k : ArcKind G.m) : 0 ≤ P.arcLen k := by
  cases k <;> simp [arcLen] <;> exact G.w_nonneg _

def ArcKind.isMacro {m : ℕ} : ArcKind m → Bool
  | .macroReset _ => true
  | _ => false

def ArcKind.isIntrastate {m : ℕ} : ArcKind m → Bool
  | .intrastate _ => true
  | _ => false

/-- Directed arc relation `HasArc P x y k` matching Definition 5.4 verbatim. -/
def HasArc (x y : StateVertex P) : ArcKind G.m → Prop
  | .intrastate e =>
      P.isNearRadial e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      ((P.stateIsInward x = true ∧ P.stateIsInward y = true ∧ P.stateShell x = P.stateShell y) ∨
       (P.stateIsOutward x = true ∧ P.stateIsOutward y = true ∧ P.stateShell x = P.stateShell y))
  | .nearTransfer e =>
      P.isNearRadial e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      ((P.stateIsInward x = true ∧ P.stateKind y = .inNative ∧ P.nativeShell (P.statePhys y) < P.stateShell x) ∨
       (P.stateIsOutward x = true ∧ P.stateKind y = .outNative ∧ P.stateShell x < P.nativeShell (P.statePhys y)))
  | .farTransfer e =>
      P.isFarPosRadial e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      ((P.stateIsInward x = true ∧ P.stateKind y = .inNative ∧
          (P.K : ℝ) ^ 2 * P.coord (P.statePhys y) < P.coord (P.statePhys x)) ∨
       (P.stateIsOutward x = true ∧ P.stateKind y = .outNative ∧
          (P.K : ℝ) ^ 2 * P.coord (P.statePhys x) < P.coord (P.statePhys y)))
  | .pivotRadial e =>
      P.isPivotRadial e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      ((0 < P.coord (P.statePhys x) ∧ P.stateIsInward x = true ∧
          P.statePhys y ∈ P.pivots ∧ P.stateKind y = .inNative) ∨
       (P.statePhys x ∈ P.pivots ∧ P.stateKind x = .outNative ∧
          0 < P.coord (P.statePhys y) ∧ P.stateKind y = .outNative))
  | .phaseSwitch =>
      P.statePhys x = P.statePhys y ∧ P.stateIsInward x = true ∧ P.stateKind y = .outNative
  | .macroReset e =>
      P.isMacro e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      P.stateKind y = .inNative

theorem hasArc_intrastate_symm {x y : StateVertex P} {e : Fin G.m}
    (h : P.HasArc x y (.intrastate e)) : P.HasArc y x (.intrastate e) := by
  refine ⟨h.1, G.toMultigraph.edgeStep_symm h.2.1, ?_⟩
  rcases h.2.2 with ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩
  · exact Or.inl ⟨hy, hx, hs.symm⟩
  · exact Or.inr ⟨hy, hx, hs.symm⟩

/-- Every radial state representation has `O(m + N)` directed arcs (`≤ 8 * m + 2 * N`). -/
theorem card_stateArcs_le :
    ∃ (arcs : Finset (StateVertex P × StateVertex P × ArcKind G.m)),
      (∀ x y k, (x, y, k) ∈ arcs ↔ P.HasArc x y k) ∧
      arcs.card ≤ 8 * G.m + 2 * G.n := by
  classical
  -- Explicitly bound the cardinality by partitioning into phaseSwitch arcs (≤ 2 * N)
  -- and edge-labeled arcs (≤ 8 per edge e : Fin G.m)!
  let switchSet : Finset (StateVertex P × StateVertex P × ArcKind G.m) :=
    (Finset.univ : Finset (StateVertex P)).image
      (fun x => (x, P.outNativeState (P.statePhys x), .phaseSwitch))
    |>.filter fun t => P.HasArc t.1 t.2.1 t.2.2
  -- Even simpler: every switch arc is uniquely determined by `(v, b : Bool)` (`inNative` or `inLower`)!
  let switchCount : Finset (Fin G.n × Bool) := Finset.univ
  -- For each edge `e : Fin G.m`, every arc labeled by `e` is uniquely determined by
  -- `(dir : Bool, xKind : CopyKind)` (at most `2 * 4 = 8` choices!) because `y`'s physical vertex
  -- is fixed by `(e, dir)` and `y`'s `CopyKind` is UNIQUELY determined by `(x, e)`!
  have huniq_y : ∀ (x y₁ y₂ : StateVertex P) (k₁ k₂ : ArcKind G.m),
      P.HasArc x y₁ k₁ → P.HasArc x y₂ k₂ →
      P.statePhys y₁ = P.statePhys y₂ →
      (∃ e, (k₁ = .intrastate e ∨ k₁ = .nearTransfer e ∨ k₁ = .farTransfer e ∨
             k₁ = .pivotRadial e ∨ k₁ = .macroReset e) ∧
            (k₂ = .intrastate e ∨ k₂ = .nearTransfer e ∨ k₂ = .farTransfer e ∨
             k₂ = .pivotRadial e ∨ k₂ = .macroReset e)) →
      y₁ = y₂ ∧ k₁ = k₂ := by
    intro x y₁ y₂ k₁ k₂ h1 h2 hpy ⟨e, hk1, hk2⟩
    -- Helper: two states with the same physical vertex, same phase (both inward or both outward),
    -- and same `stateShell` are equal!
    have hsame_shell : ∀ {a b : StateVertex P}, P.statePhys a = P.statePhys b →
        ((P.stateIsInward a = true ∧ P.stateIsInward b = true) ∨
         (P.stateIsOutward a = true ∧ P.stateIsOutward b = true)) →
        P.stateShell a = P.stateShell b → a = b := by
      intro a b hp hph hsh
      apply Subtype.ext; apply Prod.ext; exact hp
      rcases a with ⟨⟨va, ka⟩, hva⟩
      rcases b with ⟨⟨vb, kb⟩, hvb⟩
      change va = vb at hp; subst hp
      simp only [stateIsInward, stateIsOutward, stateShell, CopyKind.isInward, CopyKind.isOutward] at hph hsh ⊢
      cases ka <;> cases kb <;> simp_all
      · have h1 : 1 ≤ P.nativeShell va := by classical simp [isValidCopy] at hvb; exact hvb.2
        omega
      · have h1 : 1 ≤ P.nativeShell va := by classical simp [isValidCopy] at hva; exact hva.2
        omega
    -- Helper: `y.kind = .inNative` or `.outNative` fixes `y` from `y.phys`!
    have hfix_kind : ∀ {a b : StateVertex P}, P.statePhys a = P.statePhys b →
        P.stateKind a = P.stateKind b → a = b := by
      intro a b hp hk; apply Subtype.ext; exact Prod.ext hp hk
    -- Now case split on `k₁` and `k₂` (using disjointness of `isMacro`, `isNearRadial`, `isFarPosRadial`, `isPivotRadial`!):
    have hdisj_nm : P.isNearRadial e = true → P.isMacro e = true → False := by
      intro hn hm; have := (P.isNearRadial_iff e).mp hn; rw [hm] at this; exact Bool.noConfusion this.1
    have hdisj_fm : P.isFarPosRadial e = true → P.isMacro e = true → False := by
      intro hf hm; have := (P.isFarPosRadial_iff e).mp hf; rw [hm] at this; exact Bool.noConfusion this.1
    have hdisj_pm : P.isPivotRadial e = true → P.isMacro e = true → False := by
      intro hp hm; have := (P.isPivotRadial_iff e).mp hp; rw [hm] at this; exact Bool.noConfusion this.1
    have hdisj_nf : P.isNearRadial e = true → P.isFarPosRadial e = true → False := by
      intro hn hf; simp only [isFarPosRadial, decide_eq_true_eq, hn, Bool.true_eq_false] at hf; exact hf.2.2.2
    have hdisj_np : P.isNearRadial e = true → P.isPivotRadial e = true → False := by
      intro hn hp
      have h1 := (P.isNearRadial_iff e).mp hn
      have h2 := (P.isPivotRadial_iff e).mp hp
      rcases h2.2 with hu | hv
      · rw [(P.coord_eq_zero_iff _).mpr hu] at h1; linarith [h1.2.1]
      · rw [(P.coord_eq_zero_iff _).mpr hv] at h1; linarith [h1.2.2.1]
    have hdisj_fp : P.isFarPosRadial e = true → P.isPivotRadial e = true → False := by
      intro hf hp
      have h1 := (P.isFarPosRadial_iff e).mp hf
      have h2 := (P.isPivotRadial_iff e).mp hp
      rcases h2.2 with hu | hv
      · rw [(P.coord_eq_zero_iff _).mpr hu] at h1; linarith [h1.2.1]
      · rw [(P.coord_eq_zero_iff _).mpr hv] at h1; linarith [h1.2.2.1]
    -- Also for a near radial edge, `.intrastate e` and `.nearTransfer e` are mutually exclusive!
    have hdisj_int_near : ∀ (a b : StateVertex P), P.statePhys a = P.statePhys b →
        P.HasArc x a (.intrastate e) → P.HasArc x b (.nearTransfer e) → False := by
      intro a b hab hi hn
      rcases hi.2.2 with ⟨hxi, hai, hsh⟩ | ⟨hxo, hao, hsh⟩ <;>
      rcases hn.2.2 with ⟨hxi', _, hlt⟩ | ⟨hxo', _, hlt⟩
      · rw [← hab, hsh] at hlt
        cases hka : a.1.2 <;> simp [stateIsInward, CopyKind.isInward, stateShell, statePhys, hka] at hai hlt <;> omega
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hxi hxo'
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hxo hxi'
      · rw [← hab, hsh] at hlt
        cases hka : a.1.2 <;> simp [stateIsOutward, CopyKind.isOutward, stateShell, statePhys, hka] at hao hlt <;> omega
    rcases hk1 with rfl | rfl | rfl | rfl | rfl <;> rcases hk2 with rfl | rfl | rfl | rfl | rfl
    · -- intrastate / intrastate
      refine ⟨?_, rfl⟩
      rcases h1.2.2 with ⟨hx1, hy1, hs1⟩ | ⟨hx1, hy1, hs1⟩ <;>
      rcases h2.2.2 with ⟨hx2, hy2, hs2⟩ | ⟨hx2, hy2, hs2⟩
      · exact hsame_shell hpy (Or.inl ⟨hy1, hy2⟩) (hs1.symm.trans hs2)
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · exact hsame_shell hpy (Or.inr ⟨hy1, hy2⟩) (hs1.symm.trans hs2)
    · exact absurd h2 (fun h => hdisj_int_near y₁ y₂ hpy h1 h)
    · exact absurd h2.1 (fun hf => hdisj_nf h1.1 hf)
    · exact absurd h2.1 (fun hp => hdisj_np h1.1 hp)
    · exact absurd h2.1 (fun hm => hdisj_nm h1.1 hm)
    · exact absurd h1 (fun h => hdisj_int_near y₂ y₁ hpy.symm h2 h)
    · -- nearTransfer / nearTransfer
      refine ⟨hfix_kind hpy ?_, rfl⟩
      rcases h1.2.2 with ⟨hx1, hy1, _⟩ | ⟨hx1, hy1, _⟩ <;>
      rcases h2.2.2 with ⟨hx2, hy2, _⟩ | ⟨hx2, hy2, _⟩
      · exact hy1.trans hy2.symm
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · exact hy1.trans hy2.symm
    · exact absurd h2.1 (fun hf => hdisj_nf h1.1 hf)
    · exact absurd h2.1 (fun hp => hdisj_np h1.1 hp)
    · exact absurd h2.1 (fun hm => hdisj_nm h1.1 hm)
    · exact absurd h1.1 (fun hf => hdisj_nf h2.1 hf)
    · exact absurd h1.1 (fun hf => hdisj_nf h2.1 hf)
    · -- farTransfer / farTransfer
      refine ⟨hfix_kind hpy ?_, rfl⟩
      rcases h1.2.2 with ⟨hx1, hy1, _⟩ | ⟨hx1, hy1, _⟩ <;>
      rcases h2.2.2 with ⟨hx2, hy2, _⟩ | ⟨hx2, hy2, _⟩
      · exact hy1.trans hy2.symm
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · exact hy1.trans hy2.symm
    · exact absurd h2.1 (fun hp => hdisj_fp h1.1 hp)
    · exact absurd h2.1 (fun hm => hdisj_fm h1.1 hm)
    · exact absurd h1.1 (fun hp => hdisj_np h2.1 hp)
    · exact absurd h1.1 (fun hp => hdisj_np h2.1 hp)
    · exact absurd h1.1 (fun hp => hdisj_fp h2.1 hp)
    · -- pivotRadial / pivotRadial
      refine ⟨hfix_kind hpy ?_, rfl⟩
      rcases h1.2.2 with ⟨_, hx1, _, hy1⟩ | ⟨_, hx1, _, hy1⟩ <;>
      rcases h2.2.2 with ⟨_, hx2, _, hy2⟩ | ⟨_, hx2, _, hy2⟩
      · exact hy1.trans hy2.symm
      · rw [stateKind] at hx2; simp [stateIsInward, hx2, CopyKind.isInward] at hx1
      · rw [stateKind] at hx1; simp [stateIsInward, hx1, CopyKind.isInward] at hx2
      · exact hy1.trans hy2.symm
    · exact absurd h2.1 (fun hm => hdisj_pm h1.1 hm)
    · exact absurd h1.1 (fun hm => hdisj_nm h2.1 hm)
    · exact absurd h1.1 (fun hm => hdisj_nm h2.1 hm)
    · exact absurd h1.1 (fun hm => hdisj_fm h2.1 hm)
    · exact absurd h1.1 (fun hm => hdisj_pm h2.1 hm)
    · -- macroReset / macroReset
      exact ⟨hfix_kind hpy (h1.2.2.trans h2.2.2.symm), rfl⟩
  -- Build the exact `Finset` of all arcs by projecting from `(Fin G.m × Bool × CopyKind) ⊕ (Fin G.n × Bool)`:
  let edgeArcs : Finset (StateVertex P × StateVertex P × ArcKind G.m) :=
    (Finset.univ : Finset (Fin G.m × Bool × CopyKind)).biUnion fun ⟨e, dir, xk⟩ =>
      let ux := if dir then G.u e else G.v e
      let vy := if dir then G.v e else G.u e
      if hxv : P.isValidCopy ux xk = true then
        let x : StateVertex P := ⟨(ux, xk), hxv⟩
        ((Finset.univ : Finset (StateVertex P)).filter fun y => P.statePhys y = vy).biUnion fun y =>
          (({.intrastate e, .nearTransfer e, .farTransfer e, .pivotRadial e, .macroReset e} :
              Finset (ArcKind G.m)).filter fun k => P.HasArc x y k).image fun k => (x, y, k)
      else ∅
  let swArcs : Finset (StateVertex P × StateVertex P × ArcKind G.m) :=
    ((Finset.univ : Finset (Fin G.n × Bool)).biUnion fun ⟨v, b⟩ =>
      let xk : CopyKind := if b then .inNative else .inLower
      if hxv : P.isValidCopy v xk = true then
        {(⟨(v, xk), hxv⟩, P.outNativeState v, .phaseSwitch)}
      else ∅)
  refine ⟨edgeArcs ∪ swArcs, ?_, ?_⟩
  · intro x y k
    simp only [Finset.mem_union]
    constructor
    · rintro (he | hs)
      · simp only [edgeArcs, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
        obtain ⟨⟨e, dir, xk⟩, hmem⟩ := he
        dsimp only at hmem
        by_cases hxv : P.isValidCopy (if dir = true then G.u e else G.v e) xk = true
        · rw [dif_pos hxv] at hmem
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image] at hmem
          obtain ⟨y', _, k', ⟨_, harc⟩, heq⟩ := hmem
          rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          exact harc
        · rw [dif_neg hxv] at hmem; exact absurd hmem (Finset.notMem_empty _)
      · simp only [swArcs, Finset.mem_biUnion, Finset.mem_univ, true_and] at hs
        obtain ⟨⟨v, b⟩, hmem⟩ := hs
        dsimp only at hmem
        by_cases hxv : P.isValidCopy v (if b = true then CopyKind.inNative else CopyKind.inLower) = true
        · rw [dif_pos hxv] at hmem
          simp only [Finset.mem_singleton] at hmem
          rcases Prod.mk.inj hmem with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_, rfl⟩
          cases b <;> rfl
        · rw [dif_neg hxv] at hmem; exact absurd hmem (Finset.notMem_empty _)
    · intro harc
      cases k with
      | phaseSwitch =>
        right
        obtain ⟨hphys, hxin, hyk⟩ := harc
        have hb : ∃ b : Bool, x.1.2 = if b then .inNative else .inLower := by
          cases hk : x.1.2 with
          | inNative => exact ⟨true, rfl⟩
          | inLower => exact ⟨false, rfl⟩
          | outNative => simp [stateIsInward, hk, CopyKind.isInward] at hxin
          | outUpper => simp [stateIsInward, hk, CopyKind.isInward] at hxin
        obtain ⟨b, hb_eq⟩ := hb
        simp only [swArcs, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨(P.statePhys x, b), ?_⟩
        dsimp only
        have hxv : P.isValidCopy (P.statePhys x) (if b then .inNative else .inLower) = true := by
          rw [← hb_eq]; exact x.2
        rw [dif_pos hxv, Finset.mem_singleton]
        refine Prod.ext (Subtype.ext (Prod.ext rfl hb_eq)) (Prod.ext ?_ rfl)
        exact Subtype.ext (Prod.ext hphys.symm hyk)
      | intrastate e | nearTransfer e | farTransfer e | pivotRadial e | macroReset e =>
        left
        have hstep : G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e := harc.2.1
        obtain ⟨dir, hux, hvy⟩ : ∃ dir : Bool,
            (if dir then G.u e else G.v e) = P.statePhys x ∧
            (if dir then G.v e else G.u e) = P.statePhys y := by
          rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨true, hu, hv⟩
          · exact ⟨false, hv, hu⟩
        simp only [edgeArcs, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨(e, dir, x.1.2), ?_⟩
        dsimp only
        have hxv : P.isValidCopy (if dir then G.u e else G.v e) x.1.2 = true := by
          rw [hux]; exact x.2
        rw [dif_pos hxv]
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        have hx_eq : (⟨(if dir then G.u e else G.v e, x.1.2), hxv⟩ : StateVertex P) = x :=
          Subtype.ext (Prod.ext hux rfl)
        first
        | exact ⟨y, hvy.symm, .intrastate e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
        | exact ⟨y, hvy.symm, .nearTransfer e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
        | exact ⟨y, hvy.symm, .farTransfer e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
        | exact ⟨y, hvy.symm, .pivotRadial e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
        | exact ⟨y, hvy.symm, .macroReset e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
  · -- Cardinality bound `≤ 8 * m + 2 * N`!
    have hsw : swArcs.card ≤ 2 * G.n := by
      have hcard_fn : ∀ p : Fin G.n × Bool,
          (if hxv : P.isValidCopy p.1 (if p.2 then .inNative else .inLower) = true then
            ({(⟨(p.1, if p.2 then .inNative else .inLower), hxv⟩, P.outNativeState p.1, ArcKind.phaseSwitch)} :
              Finset (StateVertex P × StateVertex P × ArcKind G.m))
          else ∅).card ≤ 1 := by
        intro p; split_ifs <;> simp
      calc swArcs.card
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin G.n × Bool)),
              (if hxv : P.isValidCopy p.1 (if p.2 then .inNative else .inLower) = true then
                ({(⟨(p.1, if p.2 then .inNative else .inLower), hxv⟩, P.outNativeState p.1, ArcKind.phaseSwitch)} :
                  Finset (StateVertex P × StateVertex P × ArcKind G.m))
              else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin G.n × Bool)), 1 := Finset.sum_le_sum fun p _ => hcard_fn p
        _ = 2 * G.n := by simp [Fintype.card_prod, mul_comm]
    have hed : edgeArcs.card ≤ 8 * G.m := by
      calc edgeArcs.card
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin G.m × Bool × CopyKind)),
              (if hxv : P.isValidCopy (if p.2.1 then G.u p.1 else G.v p.1) p.2.2 = true then
                (((Finset.univ : Finset (StateVertex P)).filter fun y =>
                    P.statePhys y = if p.2.1 then G.v p.1 else G.u p.1).biUnion fun y =>
                  (({.intrastate p.1, .nearTransfer p.1, .farTransfer p.1, .pivotRadial p.1, .macroReset p.1} :
                      Finset (ArcKind G.m)).filter fun k =>
                        P.HasArc ⟨(if p.2.1 then G.u p.1 else G.v p.1, p.2.2), hxv⟩ y k).image
                    fun k => ((⟨(if p.2.1 then G.u p.1 else G.v p.1, p.2.2), hxv⟩ : StateVertex P), y, k))
              else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin G.m × Bool × CopyKind)), 1 := by
            apply Finset.sum_le_sum; intro ⟨e, dir, xk⟩ _
            dsimp only
            by_cases hxv : P.isValidCopy (if dir = true then G.u e else G.v e) xk = true
            · rw [dif_pos hxv, Finset.card_le_one]
              intro t₁ ht₁ t₂ ht₂
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
              obtain ⟨y₁, hy₁, k₁, ⟨hk₁, ha₁⟩, rfl⟩ := ht₁
              obtain ⟨y₂, hy₂, k₂, ⟨hk₂, ha₂⟩, rfl⟩ := ht₂
              have ⟨hy_eq, hk_eq⟩ := huniq_y _ y₁ y₂ k₁ k₂ ha₁ ha₂ (hy₁.trans hy₂.symm) ⟨e, hk₁, hk₂⟩
              rw [hy_eq, hk_eq]
            · rw [dif_neg hxv]; simp
        _ = 8 * G.m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, card_copyKind, smul_eq_mul, mul_one]
            ring
    calc (edgeArcs ∪ swArcs).card ≤ edgeArcs.card + swArcs.card := Finset.card_union_le _ _
      _ ≤ 8 * G.m + 2 * G.n := by omega

/-- Directed walks in the radial state representation. -/
inductive StateWalk (P : RadialParams G) : StateVertex P → StateVertex P → Type
  | nil (x : StateVertex P) : StateWalk P x x
  | cons {x y z : StateVertex P} (k : ArcKind G.m) (h : P.HasArc x y k)
      (rest : StateWalk P y z) : StateWalk P x z

namespace StateWalk

variable {P}

def edges : ∀ {x y : StateVertex P}, P.StateWalk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.edges + 1

def len : ∀ {x y : StateVertex P}, P.StateWalk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons k _ rest => P.arcLen k + rest.len

def maxArcLen : ∀ {x y : StateVertex P}, P.StateWalk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons k _ rest => max (P.arcLen k) rest.maxArcLen

def isMacroFree : ∀ {x y : StateVertex P}, P.StateWalk x y → Prop
  | _, _, .nil _ => True
  | _, _, .cons k _ rest => k.isMacro = false ∧ rest.isMacroFree

def append : ∀ {x y z : StateVertex P}, P.StateWalk x y → P.StateWalk y z → P.StateWalk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons k h rest, q => .cons k h (rest.append q)

theorem len_nonneg : ∀ {x y : StateVertex P} (p : P.StateWalk x y), 0 ≤ p.len
  | _, _, .nil _ => le_refl 0
  | _, _, .cons k _ rest => add_nonneg (P.arcLen_nonneg k) rest.len_nonneg

theorem maxArcLen_nonneg : ∀ {x y : StateVertex P} (p : P.StateWalk x y), 0 ≤ p.maxArcLen
  | _, _, .nil _ => le_refl 0
  | _, _, .cons k _ rest => le_trans (P.arcLen_nonneg k) (le_max_left _ _)

theorem len_append : ∀ {x y z : StateVertex P} (p : P.StateWalk x y) (q : P.StateWalk y z),
    (p.append q).len = p.len + q.len
  | _, _, _, .nil _, q => by simp [append, len]
  | _, _, _, .cons k _ rest, q => by simp [append, len, rest.len_append q, add_assoc]

theorem maxArcLen_append : ∀ {x y z : StateVertex P} (p : P.StateWalk x y) (q : P.StateWalk y z),
    (p.append q).maxArcLen = max p.maxArcLen q.maxArcLen
  | _, _, _, .nil _, q => by simp [append, maxArcLen, max_eq_right q.maxArcLen_nonneg]
  | _, _, _, .cons k _ rest, q => by simp [append, maxArcLen, rest.maxArcLen_append q, max_assoc]

theorem isMacroFree_append : ∀ {x y z : StateVertex P} (p : P.StateWalk x y) (q : P.StateWalk y z),
    (p.append q).isMacroFree ↔ p.isMacroFree ∧ q.isMacroFree
  | _, _, _, .nil _, _ => by simp [append, isMacroFree]
  | _, _, _, .cons _ _ rest, q => by simp [append, isMacroFree, rest.isMacroFree_append q, and_assoc]

/-- Project a state walk to a physical walk in `G` by omitting zero-cost phase switches. -/
def project : ∀ {x y : StateVertex P}, P.StateWalk x y → G.toMultigraph.Walk (P.statePhys x) (P.statePhys y)
  | _, _, .nil x => .nil (P.statePhys x)
  | _, _, .cons k h rest =>
    match k, h with
    | .intrastate e, h => .cons e h.2.1 rest.project
    | .nearTransfer e, h => .cons e h.2.1 rest.project
    | .farTransfer e, h => .cons e h.2.1 rest.project
    | .pivotRadial e, h => .cons e h.2.1 rest.project
    | .phaseSwitch, h => h.1 ▸ rest.project
    | .macroReset e, h => .cons e h.2.1 rest.project

/-- Every state walk projects to a physical walk of the exact same length (no underestimates). -/
theorem project_len : ∀ {x y : StateVertex P} (p : P.StateWalk x y),
    p.project.len = p.len
  | _, _, .nil _ => rfl
  | _, _, .cons k h rest => by
    cases k with
    | intrastate e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]
    | nearTransfer e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]
    | farTransfer e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]
    | pivotRadial e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]
    | phaseSwitch =>
      rcases h with ⟨hphys, _, _⟩
      dsimp only [project, len, arcLen]
      rw [zero_add, ← rest.project_len]
      have hrec : ∀ {a b c : Fin G.n} (heq : a = b) (w : G.toMultigraph.Walk b c),
          (heq ▸ w : G.toMultigraph.Walk a c).len = w.len := by
        rintro a _ c rfl w; rfl
      exact hrec hphys rest.project
    | macroReset e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]

end StateWalk

/-! ### Bidirectional Blocks and Acyclicity of the Macro-Free Block Quotient -/

/-- Two states belong to the same bidirectional block iff they are connected by intrastate arcs. -/
def InSameBlock : StateVertex P → StateVertex P → Prop :=
  Relation.ReflTransGen (fun x y => ∃ e : Fin G.m, P.HasArc x y (.intrastate e))

theorem inSameBlock_refl (x : StateVertex P) : P.InSameBlock x x :=
  Relation.ReflTransGen.refl

theorem inSameBlock_symm {x y : StateVertex P} (h : P.InSameBlock x y) : P.InSameBlock y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, he⟩ := hstep
    exact Relation.ReflTransGen.head ⟨e, P.hasArc_intrastate_symm he⟩ ih

theorem inSameBlock_trans {x y z : StateVertex P}
    (h1 : P.InSameBlock x y) (h2 : P.InSameBlock y z) : P.InSameBlock x z :=
  Relation.ReflTransGen.trans h1 h2

/-- Phase rank `∈ {0, 1, 2, 3}` of a state:
`0` positive inward, `1` pivot inward, `2` pivot outward, `3` positive outward. -/
noncomputable def statePhase (z : StateVertex P) : ℕ := by
  classical
  exact if P.stateIsInward z = true then
    if P.statePhys z ∈ P.pivots then 1 else 0
  else
    if P.statePhys z ∈ P.pivots then 2 else 3

/-- Signed numerical shell bottom: `-stateBottom` on phase `0`, `0` on pivots, `+stateBottom` on phase `3`. -/
noncomputable def stateSignedBottom (z : StateVertex P) : ℝ := by
  classical
  exact if P.statePhys z ∈ P.pivots then 0
    else if P.stateIsInward z = true then - P.stateBottom z
    else P.stateBottom z

/-- Strict lexicographic DAG potential on states. -/
def LexLt (a b : ℕ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lexLt_irrefl (a : ℕ × ℝ) : ¬ LexLt a a := by
  rintro (h | ⟨_, h⟩) <;> linarith

theorem lexLt_trans {a b c : ℕ × ℝ} (h1 : LexLt a b) (h2 : LexLt b c) : LexLt a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

noncomputable def statePot (z : StateVertex P) : ℕ × ℝ :=
  (P.statePhase z, P.stateSignedBottom z)

/-- Every intrastate arc preserves the state potential `(phase, signedBottom)`. -/
theorem intrastate_preserves_pot {x y : StateVertex P} {e : Fin G.m}
    (h : P.HasArc x y (.intrastate e)) : P.statePot x = P.statePot y := by
  classical
  have hne := (P.isNearRadial_iff e).mp h.1
  have hx_pos : 0 < P.coord (P.statePhys x) := by
    rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> [exact hne.2.1; exact hne.2.2.1]
  have hy_pos : 0 < P.coord (P.statePhys y) := by
    rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h2]; rw [← h1]] <;> [exact hne.2.2.1; exact hne.2.1]
  have hxp : P.statePhys x ∉ P.pivots := (P.coord_pos_iff _).mp hx_pos
  have hyp : P.statePhys y ∉ P.pivots := (P.coord_pos_iff _).mp hy_pos
  have hanc := P.compAnchor_eq_of_nearEdge h.1 h.2.1
  simp only [statePhys] at hxp hyp hanc
  rcases h.2.2 with ⟨hxi, hyi, hsh⟩ | ⟨hxo, hyo, hsh⟩
  · simp [statePot, statePhase, stateSignedBottom, stateBottom, statePhys, hxi, hyi, hxp, hyp, hanc, hsh]
  · have hxi : P.stateIsInward x = false := by
      cases hk : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hxo ⊢
    have hyi : P.stateIsInward y = false := by
      cases hk : y.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hyo ⊢
    simp [statePot, statePhase, stateSignedBottom, stateBottom, statePhys, hxi, hyi, hxp, hyp, hanc, hsh]

/-- `statePot` is constant on every bidirectional block. -/
theorem inSameBlock_preserves_pot {x y : StateVertex P} (h : P.InSameBlock x y) :
    P.statePot x = P.statePot y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨e, he⟩ := hstep
    exact ih.trans (P.intrastate_preserves_pot he)

/-- Every macro-free non-intrastate arc strictly increases `statePot`! -/
theorem macroFree_nonIntrastate_pot_lt {x y : StateVertex P} {k : ArcKind G.m}
    (h : P.HasArc x y k) (hnm : k.isMacro = false) (hni : k.isIntrastate = false) :
    LexLt (P.statePot x) (P.statePot y) := by
  classical
  have hK1 : (1 : ℝ) < (P.K : ℝ) := by linarith [P.K_real_ge_two]
  have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
  cases k with
  | intrastate e => simp [ArcKind.isIntrastate] at hni
  | macroReset e => simp [ArcKind.isMacro] at hnm
  | nearTransfer e =>
    have hne := (P.isNearRadial_iff e).mp h.1
    have hx_pos : 0 < P.coord (P.statePhys x) := by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> [exact hne.2.1; exact hne.2.2.1]
    have hy_pos : 0 < P.coord (P.statePhys y) := by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h2]; rw [← h1]] <;> [exact hne.2.2.1; exact hne.2.1]
    have hxp : P.statePhys x ∉ P.pivots := (P.coord_pos_iff _).mp hx_pos
    have hyp : P.statePhys y ∉ P.pivots := (P.coord_pos_iff _).mp hy_pos
    have hanc := P.compAnchor_eq_of_nearEdge h.1 h.2.1
    have ha : 0 < P.compAnchor (P.statePhys x) := P.compAnchor_pos hx_pos
    simp only [statePhys] at hxp hyp hanc ha
    rcases h.2.2 with ⟨hxi, hyk, hlt⟩ | ⟨hxo, hyk, hlt⟩
    · have hyi : P.stateIsInward y = true := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      have hsh_y : P.stateShell y = P.nativeShell (P.statePhys y) := by
        unfold stateKind at hyk; unfold stateShell; rw [hyk]; rfl
      right
      refine ⟨by simp [statePot, statePhase, statePhys, hxi, hyi, hxp, hyp], ?_⟩
      simp only [statePot, stateSignedBottom, statePhys, hxp, hyp, ↓reduceIte, hxi, hyi, stateBottom, hanc, hsh_y]
      have hpow : (P.K : ℝ) ^ (P.nativeShell y.1.1) < (P.K : ℝ) ^ (P.stateShell x) :=
        pow_lt_pow_right₀ hK1 hlt
      have hha : 0 < P.compAnchor y.1.1 := by rw [← hanc]; exact ha
      have hmul := mul_lt_mul_of_pos_left hpow hha
      linarith
    · have hxi : P.stateIsInward x = false := by
        cases hk : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hxo ⊢
      have hyi : P.stateIsInward y = false := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      have hsh_y : P.stateShell y = P.nativeShell (P.statePhys y) := by
        unfold stateKind at hyk; unfold stateShell; rw [hyk]; rfl
      right
      refine ⟨by simp [statePot, statePhase, statePhys, hxi, hyi, hxp, hyp], ?_⟩
      simp only [statePot, stateSignedBottom, statePhys, hxp, hyp, ↓reduceIte, hxi, hyi, Bool.false_eq_true,
        stateBottom, hanc, hsh_y]
      have hpow : (P.K : ℝ) ^ (P.stateShell x) < (P.K : ℝ) ^ (P.nativeShell y.1.1) :=
        pow_lt_pow_right₀ hK1 hlt
      have hha : 0 < P.compAnchor y.1.1 := by rw [← hanc]; exact ha
      exact mul_lt_mul_of_pos_left hpow hha
  | farTransfer e =>
    have hf := (P.isFarPosRadial_iff e).mp h.1
    have hx_pos : 0 < P.coord (P.statePhys x) := by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> [exact hf.2.1; exact hf.2.2.1]
    have hy_pos : 0 < P.coord (P.statePhys y) := by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h2]; rw [← h1]] <;> [exact hf.2.2.1; exact hf.2.1]
    have hxp : P.statePhys x ∉ P.pivots := (P.coord_pos_iff _).mp hx_pos
    have hyp : P.statePhys y ∉ P.pivots := (P.coord_pos_iff _).mp hy_pos
    rcases h.2.2 with ⟨hxi, hyk, hgt⟩ | ⟨hxo, hyk, hgt⟩
    · have hyi : P.stateIsInward y = true := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      have ⟨_, hbx⟩ := P.inward_state_bounds hx_pos hxi
      have ⟨hby, _⟩ := P.inward_state_bounds hy_pos hyi
      have hbot_lt : P.stateBottom y < P.stateBottom x := by
        have hsq : (0 : ℝ) < (P.K : ℝ) ^ 2 := sq_pos_of_pos hKpos
        nlinarith
      right
      refine ⟨by simp [statePot, statePhase, hxi, hyi, hxp, hyp], ?_⟩
      simp only [statePot, stateSignedBottom, hxp, hyp, ↓reduceIte, hxi, hyi]
      linarith
    · have hxi : P.stateIsInward x = false := by
        cases hk : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hxo ⊢
      have hyi : P.stateIsInward y = false := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      have ⟨hbx, _⟩ := P.outward_state_bounds hx_pos hxo
      have ⟨_, hy_hi⟩ := P.nativeShell_spec hy_pos
      have hsh_y : P.stateShell y = P.nativeShell (P.statePhys y) := by
        unfold stateKind at hyk; unfold stateShell; rw [hyk]; rfl
      have hby_gt : P.coord (P.statePhys y) < (P.K : ℝ) * P.stateBottom y := by
        simp only [stateBottom, hsh_y, statePhys] at hy_hi ⊢
        rw [pow_succ] at hy_hi; linarith
      have hbot_lt : P.stateBottom x < P.stateBottom y := by
        have : (P.K : ℝ) * P.stateBottom x ≤ (P.K : ℝ) ^ 2 * P.coord (P.statePhys x) := by
          rw [sq]; nlinarith
        nlinarith
      right
      refine ⟨by simp [statePot, statePhase, hxi, hyi, hxp, hyp], ?_⟩
      simp only [statePot, stateSignedBottom, hxp, hyp, ↓reduceIte, hxi, hyi, Bool.false_eq_true]
      exact hbot_lt
  | pivotRadial e =>
    rcases h.2.2 with ⟨hx_pos, hxi, hyp, hyk⟩ | ⟨hxp, hxk, hy_pos, hyk⟩
    · have hxp : P.statePhys x ∉ P.pivots := (P.coord_pos_iff _).mp hx_pos
      have hyi : P.stateIsInward y = true := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      left; simp [statePot, statePhase, hxi, hyi, hxp, hyp]
    · have hyp : P.statePhys y ∉ P.pivots := (P.coord_pos_iff _).mp hy_pos
      have hxi : P.stateIsInward x = false := by simp [stateIsInward, stateKind] at hxk ⊢; rw [hxk]; rfl
      have hyi : P.stateIsInward y = false := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      left; simp [statePot, statePhase, hxi, hyi, hxp, hyp]
  | phaseSwitch =>
    obtain ⟨hphys, hxi, hyk⟩ := h
    have hyi : P.stateIsInward y = false := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
    left
    by_cases hxp : P.statePhys x ∈ P.pivots
    · have hyp : P.statePhys y ∈ P.pivots := hphys ▸ hxp
      simp [statePot, statePhase, hxi, hyi, hxp, hyp]
    · have hyp : P.statePhys y ∉ P.pivots := hphys ▸ hxp
      simp [statePot, statePhase, hxi, hyi, hxp, hyp]

/-- **Macro-Free Block Quotient Acyclicity**:
Every closed macro-free state walk stays entirely within a single bidirectional block (uses
only intrastate arcs). In particular, contracting blocks yields a finite DAG! -/
theorem closed_macroFree_walk_intrastate {z : StateVertex P} (w : P.StateWalk z z)
    (hmf : w.isMacroFree) :
    ∀ {a b : StateVertex P} (p : P.StateWalk a b),
      p.isMacroFree → P.statePot a = P.statePot b →
      P.InSameBlock a b := by
  intro a b p hpmf hpeq
  -- Prove by induction on `p` that `statePot` is nondecreasing along any macro-free walk,
  -- and strictly increases if any non-intrastate arc is taken!
  have hmono : ∀ {x y : StateVertex P} (q : P.StateWalk x y), q.isMacroFree →
      (P.statePot x = P.statePot y ∧ P.InSameBlock x y) ∨ LexLt (P.statePot x) (P.statePot y) := by
    intro x y q hq
    induction q with
    | nil x => exact Or.inl ⟨rfl, P.inSameBlock_refl x⟩
    | cons k h rest ih =>
      rcases ih hq.2 with ⟨heq, hblk⟩ | hlt
      · by_cases hint : k.isIntrastate = true
        · cases k with
          | intrastate e =>
            have hp1 := P.intrastate_preserves_pot h
            exact Or.inl ⟨hp1.trans heq, Relation.ReflTransGen.head ⟨e, h⟩ hblk⟩
          | _ => simp [ArcKind.isIntrastate] at hint
        · have hni : k.isIntrastate = false := Bool.eq_false_iff.mpr hint
          have hlt1 := P.macroFree_nonIntrastate_pot_lt h hq.1 hni
          exact Or.inr (heq ▸ hlt1)
      · by_cases hint : k.isIntrastate = true
        · cases k with
          | intrastate e =>
            have hp1 := P.intrastate_preserves_pot h
            exact Or.inr (hp1.symm ▸ hlt)
          | _ => simp [ArcKind.isIntrastate] at hint
        · have hni : k.isIntrastate = false := Bool.eq_false_iff.mpr hint
          exact Or.inr (lexLt_trans (P.macroFree_nonIntrastate_pot_lt h hq.1 hni) hlt)
  rcases hmono p hpmf with ⟨_, hblk⟩ | hlt
  · exact hblk
  · rw [hpeq] at hlt; exact absurd hlt (lexLt_irrefl _)

/-- Equivalence relation of bidirectional blocks on `StateVertex P`. -/
def blockSetoid : Setoid (StateVertex P) where
  r := P.InSameBlock
  iseqv := ⟨P.inSameBlock_refl, P.inSameBlock_symm, P.inSameBlock_trans⟩

/-- Number of bidirectional blocks. -/
noncomputable def numBlocks : ℕ := by
  classical exact Fintype.card (Quotient P.blockSetoid)

/-- Canonical index of each bidirectional block in `Fin P.numBlocks`. -/
noncomputable def blockEquiv : Quotient P.blockSetoid ≃ Fin P.numBlocks := by
  classical exact Fintype.equivFin (Quotient P.blockSetoid)

noncomputable def blockOf (z : StateVertex P) : Fin P.numBlocks :=
  P.blockEquiv (Quotient.mk P.blockSetoid z)

theorem blockOf_eq_iff (x y : StateVertex P) :
    P.blockOf x = P.blockOf y ↔ P.InSameBlock x y := by
  unfold blockOf
  rw [P.blockEquiv.apply_eq_iff_eq, Quotient.eq]
  rfl

/-- Well-defined potential of each bidirectional block. -/
noncomputable def blockPot (B : Fin P.numBlocks) : ℕ × ℝ :=
  Quotient.lift P.statePot (fun _ _ h => P.inSameBlock_preserves_pot h) (P.blockEquiv.symm B)

theorem blockPot_blockOf (z : StateVertex P) : P.blockPot (P.blockOf z) = P.statePot z := by
  unfold blockPot blockOf
  rw [Equiv.symm_apply_apply]; rfl

/-- The macro-free block quotient `Digraph` on `Fin P.numBlocks` vertices. -/
noncomputable def blockQuotientDigraph : Digraph := by
  classical
  let adjFn : Fin P.numBlocks → List (Fin P.numBlocks) := fun B =>
    (List.finRange P.numBlocks).filter fun C =>
      decide (B ≠ C ∧ ∃ x y : StateVertex P, ∃ k : ArcKind G.m,
        P.blockOf x = B ∧ P.blockOf y = C ∧ P.HasArc x y k ∧ k.isMacro = false)
  exact
    { k := P.numBlocks
      l := ∑ B : Fin P.numBlocks, (adjFn B).length
      adj := adjFn
      adj_sum_len := le_refl _ }

theorem mem_blockQuotient_adj_iff (B C : Fin P.numBlocks) :
    C ∈ P.blockQuotientDigraph.adj B ↔
      B ≠ C ∧ ∃ x y : StateVertex P, ∃ k : ArcKind G.m,
        P.blockOf x = B ∧ P.blockOf y = C ∧ P.HasArc x y k ∧ k.isMacro = false := by
  classical
  change C ∈ (List.finRange P.numBlocks).filter (fun C =>
      decide (B ≠ C ∧ ∃ x y : StateVertex P, ∃ k : ArcKind G.m,
        P.blockOf x = B ∧ P.blockOf y = C ∧ P.HasArc x y k ∧ k.isMacro = false)) ↔ _
  rw [List.mem_filter]
  simp

/-- Every arc of the macro-free block quotient strictly increases `blockPot`, so the
quotient graph is a DAG (`IsDAG`)! -/
theorem blockQuotient_isDAG : P.blockQuotientDigraph.IsDAG := by
  have harc_lt : ∀ B C : Fin P.blockQuotientDigraph.k, C ∈ P.blockQuotientDigraph.adj B →
      LexLt (P.blockPot B) (P.blockPot C) := by
    intro B C hBC
    obtain ⟨hne, x, y, k, hxB, hyC, harc, hnm⟩ := (P.mem_blockQuotient_adj_iff B C).mp hBC
    have hni : k.isIntrastate = false := by
      cases hk : k.isIntrastate with
      | false => rfl
      | true =>
        cases k with
        | intrastate e =>
          exfalso; apply hne
          rw [← hxB, ← hyC, P.blockOf_eq_iff]
          exact Relation.ReflTransGen.single ⟨e, harc⟩
        | _ => simp [ArcKind.isIntrastate] at hk
    rw [← hxB, ← hyC, P.blockPot_blockOf, P.blockPot_blockOf]
    exact P.macroFree_nonIntrastate_pot_lt harc hnm hni
  have hwalk_lt : ∀ {B C : Fin P.blockQuotientDigraph.k} (p : P.blockQuotientDigraph.Walk B C),
      0 < p.edges → LexLt (P.blockPot B) (P.blockPot C) := by
    intro B C p hp
    induction p with
    | nil _ => simp [Digraph.Walk.edges] at hp
    | cons h rest ih =>
      rename_i A B' C'
      have h1 := harc_lt A B' h
      cases rest with
      | nil _ => exact h1
      | cons h' rest' =>
        exact lexLt_trans h1 (ih (by simp [Digraph.Walk.edges]))
  intro B p
  by_contra hne
  have hpos : 0 < p.edges := by omega
  exact lexLt_irrefl (P.blockPot B) (hwalk_lt p hpos)

/-! ### Section 2: Generic Geodesic-Lifting Theorem (`radial_geodesic_lift`) -/

/-- A physical walk uses only radial (`isMacro = false`) edges. -/
def WalkIsRadial : ∀ {x y : Fin G.n}, G.toMultigraph.Walk x y → Prop
  | _, _, .nil _ => True
  | _, _, .cons e _ rest => P.isMacro e = false ∧ WalkIsRadial rest

theorem walkIsRadial_append : ∀ {x y z : Fin G.n}
    (p : G.toMultigraph.Walk x y) (q : G.toMultigraph.Walk y z),
    P.WalkIsRadial (p.append q) ↔ P.WalkIsRadial p ∧ P.WalkIsRadial q
  | _, _, _, .nil _, _ => by simp [Multigraph.Walk.append, WalkIsRadial]
  | _, _, _, .cons _ _ rest, q => by simp [Multigraph.Walk.append, WalkIsRadial, walkIsRadial_append rest q, and_assoc]

/-- Prefix inward oscillation condition on a walk `w`: for every earlier vertex `a` and later
vertex `b` on `w`, `coord b ≤ K * coord a`. -/
def InwardOscBound : ∀ {x y : Fin G.n}, G.toMultigraph.Walk x y → Prop
  | _, _, .nil _ => True
  | x, _, .cons _ _ rest =>
      (∀ z ∈ rest.support, P.coord z ≤ (P.K : ℝ) * P.coord x) ∧ InwardOscBound rest

/-- Suffix outward oscillation condition on a walk `w`: for every earlier vertex `a` and later
vertex `b` on `w`, `coord a ≤ K * coord b`. -/
def OutwardOscBound : ∀ {x y : Fin G.n}, G.toMultigraph.Walk x y → Prop
  | _, _, .nil _ => True
  | x, _, .cons _ _ rest =>
      (∀ z ∈ rest.support, P.coord x ≤ (P.K : ℝ) * P.coord z) ∧ OutwardOscBound rest

/-- **Inward Prefix Lifting**: Any radial walk `w : G.Walk x y` satisfying `InwardOscBound`
lifts to a macro-free state walk from `inNativeState x` to an inward copy of `y` of equal length. -/
theorem lift_inward_prefix {x y : Fin G.n} (w : G.toMultigraph.Walk x y)
    (hrad : P.WalkIsRadial w) (hosc : P.InwardOscBound w) :
    ∃ z : StateVertex P, P.statePhys z = y ∧ P.stateIsInward z = true ∧
      ∃ q : P.StateWalk (P.inNativeState x) z, q.isMacroFree ∧ q.len = w.len := by
  -- Strengthened induction carrying the running minimum shell anchor `s` (`0 < coord s`):
  have hgen : ∀ {a b : Fin G.n} (p : G.toMultigraph.Walk a b),
      P.WalkIsRadial p → P.InwardOscBound p →
      ∀ (za : StateVertex P), P.statePhys za = a → P.stateIsInward za = true →
        (0 < P.coord a → ∃ s : Fin G.n, 0 < P.coord s ∧
          P.compAnchor s = P.compAnchor a ∧ P.nativeShell s = P.stateShell za ∧
          ∀ u ∈ p.support, P.coord u ≤ (P.K : ℝ) * P.coord s) →
        ∃ zb : StateVertex P, P.statePhys zb = b ∧ P.stateIsInward zb = true ∧
          ∃ q : P.StateWalk za zb, q.isMacroFree ∧ q.len = p.len := by
    intro a b p
    induction p with
    | nil a =>
      intro _ _ za hpa hza _
      exact ⟨za, hpa, hza, .nil za, trivial, rfl⟩
    | cons e hstep rest ih =>
      rename_i a₀ a₁ b₀
      intro ⟨he_rad, hrest_rad⟩ ⟨ha0_osc, hrest_osc⟩ za hpa hza hinv
      -- First check `0 < P.coord a₀` (if `coord a₀ = 0`, then `coord a₁ ≤ K * 0 = 0`, contradicting `no_pivot_radial`!):
      have ha0_pos : 0 < P.coord a₀ := by
        by_contra hle
        have h0 : P.coord a₀ = 0 := le_antisymm (not_lt.mp hle) (P.coord_nonneg a₀)
        have h1 : P.coord a₁ = 0 := by
          have := ha0_osc a₁ rest.head_mem_support
          rw [h0, mul_zero] at this
          exact le_antisymm this (P.coord_nonneg a₁)
        have hp0 : a₀ ∈ P.pivots := (P.coord_eq_zero_iff a₀).mp h0
        have hp1 : a₁ ∈ P.pivots := (P.coord_eq_zero_iff a₁).mp h1
        apply P.no_pivot_radial e he_rad
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hp0, hp1⟩
        · exact ⟨hp1, hp0⟩
      obtain ⟨s, hs_pos, hs_anc, hs_sh, hs_bound⟩ := hinv ha0_pos
      -- Case split on `a₁ ∈ pivots` vs near radial vs far positive radial:
      by_cases ha1_piv : a₁ ∈ P.pivots
      · -- Pivot radial arc `za → inNativeState a₁`!
        have hpiv_e : P.isPivotRadial e = true := by
          rw [P.isPivotRadial_iff]
          refine ⟨he_rad, ?_⟩
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ha1_piv; exact Or.inl ha1_piv
        have harc : P.HasArc za (P.inNativeState a₁) (.pivotRadial e) :=
          ⟨hpiv_e, hpa.symm ▸ hstep, Or.inl ⟨hpa.symm ▸ ha0_pos, hza, ha1_piv, rfl⟩⟩
        have hinv_next : 0 < P.coord a₁ → ∃ s' : Fin G.n, 0 < P.coord s' ∧
            P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.inNativeState a₁) ∧
            ∀ u ∈ rest.support, P.coord u ≤ (P.K : ℝ) * P.coord s' := fun hpos =>
          absurd ha1_piv ((P.coord_pos_iff a₁).mp hpos)
        obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
          ih hrest_rad hrest_osc (P.inNativeState a₁) rfl rfl hinv_next
        exact ⟨zb, hpb, hzb, .cons (.pivotRadial e) harc qrest, ⟨rfl, hqmf⟩, by
          simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
      · have ha1_pos : 0 < P.coord a₁ := (P.coord_pos_iff a₁).mpr ha1_piv
        by_cases hnear : P.isNearRadial e = true
        · -- Near radial edge: `compAnchor a₁ = compAnchor a₀ = compAnchor s`, and `nativeShell a₁ ≤ stateShell za + 1`!
          have hanc01 : P.compAnchor a₀ = P.compAnchor a₁ := P.compAnchor_eq_of_nearEdge hnear hstep
          have hsh_le : P.nativeShell a₁ ≤ P.stateShell za + 1 := by
            have ⟨hs_lo, hs_hi⟩ := P.nativeShell_spec hs_pos
            have ⟨ha1_lo, _⟩ := P.nativeShell_spec ha1_pos
            have hbound := hs_bound a₁ (List.mem_cons_of_mem _ rest.head_mem_support)
            have ha1_lt : P.coord a₁ < P.compAnchor a₁ * (P.K : ℝ) ^ (P.stateShell za + 2) := by
              rw [← hanc01, ← hs_anc, ← hs_sh, pow_succ]
              have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
              have : (P.K : ℝ) * P.coord s < (P.K : ℝ) * (P.compAnchor s * (P.K : ℝ) ^ (P.nativeShell s + 1)) :=
                mul_lt_mul_of_pos_left hs_hi hKpos
              linarith
            by_contra hgt; push Not at hgt
            have hpow : (P.K : ℝ) ^ (P.stateShell za + 2) ≤ (P.K : ℝ) ^ (P.nativeShell a₁) :=
              pow_le_pow_right₀ (by linarith [P.K_real_ge_two]) (by omega)
            have := mul_le_mul_of_nonneg_left hpow (le_of_lt (P.compAnchor_pos ha1_pos))
            linarith
          by_cases hlt : P.nativeShell a₁ < P.stateShell za
          · -- Inward near transfer `za → inNativeState a₁`!
            have harc : P.HasArc za (P.inNativeState a₁) (.nearTransfer e) :=
              ⟨hnear, hpa.symm ▸ hstep, Or.inl ⟨hza, rfl, hlt⟩⟩
            have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
                P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.inNativeState a₁) ∧
                ∀ u ∈ rest.support, P.coord u ≤ (P.K : ℝ) * P.coord s' := by
              intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
              cases rest with
              | nil _ =>
                simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
                nlinarith [P.K_real_ge_two]
              | cons _ _ r' =>
                simp only [Multigraph.Walk.support, List.mem_cons] at hu
                rcases hu with rfl | hu'
                · nlinarith [P.K_real_ge_two]
                · exact hrest_osc.1 u hu'
            obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
              ih hrest_rad hrest_osc (P.inNativeState a₁) rfl rfl hinv_next
            exact ⟨zb, hpb, hzb, .cons (.nearTransfer e) harc qrest, ⟨rfl, hqmf⟩, by
              simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
          · -- Intrastate near arc `za → z₁` at the SAME shell `stateShell za`!
            have hcases : P.nativeShell a₁ = P.stateShell za ∨ P.nativeShell a₁ = P.stateShell za + 1 := by omega
            obtain ⟨z₁, hz₁_phys, hz₁_in, hz₁_sh⟩ :
                ∃ z₁ : StateVertex P, P.statePhys z₁ = a₁ ∧ P.stateIsInward z₁ = true ∧
                  P.stateShell z₁ = P.stateShell za := by
              rcases hcases with heq | heq
              · exact ⟨P.inNativeState a₁, rfl, rfl, heq⟩
              · exact ⟨P.inLowerState a₁ ha1_pos (by omega), rfl, rfl, by
                  simp [inLowerState, stateShell, heq]⟩
            have harc : P.HasArc za z₁ (.intrastate e) :=
              ⟨hnear, by rw [hpa, hz₁_phys]; exact hstep, Or.inl ⟨hza, hz₁_in, hz₁_sh.symm⟩⟩
            have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
                P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell z₁ ∧
                ∀ u ∈ rest.support, P.coord u ≤ (P.K : ℝ) * P.coord s' := fun _ =>
              ⟨s, hs_pos, hs_anc.trans hanc01, hs_sh.trans hz₁_sh.symm,
                fun u hu => hs_bound u (List.mem_cons_of_mem _ hu)⟩
            obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
              ih hrest_rad hrest_osc z₁ hz₁_phys hz₁_in hinv_next
            exact ⟨zb, hpb, hzb, .cons (.intrastate e) harc qrest, ⟨rfl, hqmf⟩, by
              simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
        · -- Far positive radial edge: `coord a₁ ≤ K * coord a₀ < K^2 * coord a₀`, so MUST be descending (`K^2 * coord a₁ < coord a₀`)!
          have hnearF : P.isNearRadial e = false := Bool.eq_false_iff.mpr hnear
          have hfar : P.isFarPosRadial e = true := by
            classical
            simp only [isFarPosRadial, decide_eq_true_eq, he_rad, hnearF, true_and, and_true]
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨ha0_pos, ha1_pos⟩; exact ⟨ha1_pos, ha0_pos⟩
          have hfar_gt := ((P.isFarPosRadial_iff e).mp hfar).2.2.2
          have hbound01 := ha0_osc a₁ rest.head_mem_support
          have hdesc : (P.K : ℝ) ^ 2 * P.coord a₁ < P.coord a₀ := by
            have hK2 : (P.K : ℝ) < (P.K : ℝ) ^ 2 := by nlinarith [P.K_real_ge_two]
            have hnot_asc : ¬ ((P.K : ℝ) ^ 2 * P.coord a₀ < P.coord a₁) := by nlinarith
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hfar_gt.resolve_right hnot_asc
            · exact hfar_gt.resolve_left hnot_asc
          have harc : P.HasArc za (P.inNativeState a₁) (.farTransfer e) :=
            ⟨hfar, hpa.symm ▸ hstep, Or.inl ⟨hza, rfl, by rw [hpa]; exact hdesc⟩⟩
          have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
              P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.inNativeState a₁) ∧
              ∀ u ∈ rest.support, P.coord u ≤ (P.K : ℝ) * P.coord s' := by
            intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
            cases rest with
            | nil _ =>
              simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
              nlinarith [P.K_real_ge_two]
            | cons _ _ r' =>
              simp only [Multigraph.Walk.support, List.mem_cons] at hu
              rcases hu with rfl | hu'
              · nlinarith [P.K_real_ge_two]
              · exact hrest_osc.1 u hu'
          obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
            ih hrest_rad hrest_osc (P.inNativeState a₁) rfl rfl hinv_next
          exact ⟨zb, hpb, hzb, .cons (.farTransfer e) harc qrest, ⟨rfl, hqmf⟩, by
            simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
  refine hgen w hrad hosc (P.inNativeState x) rfl rfl (fun hx => ⟨x, hx, rfl, rfl, fun u hu => ?_⟩)
  cases w with
  | nil _ =>
    simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
    nlinarith [P.K_real_ge_two]
  | cons _ _ rest =>
    simp only [Multigraph.Walk.support, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · nlinarith [P.K_real_ge_two]
    · exact hosc.1 u hu'

/-- **Outward Suffix Lifting**: Any radial walk `w : G.Walk x y` satisfying `OutwardOscBound`
lifts to a macro-free state walk from `outNativeState x` to an outward copy of `y` of equal length. -/
theorem lift_outward_suffix {x y : Fin G.n} (w : G.toMultigraph.Walk x y)
    (hrad : P.WalkIsRadial w) (hosc : P.OutwardOscBound w) :
    ∃ z : StateVertex P, P.statePhys z = y ∧ P.stateIsOutward z = true ∧
      ∃ q : P.StateWalk (P.outNativeState x) z, q.isMacroFree ∧ q.len = w.len := by
  have hgen : ∀ {a b : Fin G.n} (p : G.toMultigraph.Walk a b),
      P.WalkIsRadial p → P.OutwardOscBound p →
      ∀ (za : StateVertex P), P.statePhys za = a → P.stateIsOutward za = true →
        (a ∈ P.pivots → P.stateKind za = .outNative) →
        (0 < P.coord a → ∃ s : Fin G.n, 0 < P.coord s ∧
          P.compAnchor s = P.compAnchor a ∧ P.nativeShell s = P.stateShell za ∧
          ∀ u ∈ p.support, P.coord s ≤ (P.K : ℝ) * P.coord u) →
        ∃ zb : StateVertex P, P.statePhys zb = b ∧ P.stateIsOutward zb = true ∧
          ∃ q : P.StateWalk za zb, q.isMacroFree ∧ q.len = p.len := by
    intro a b p
    induction p with
    | nil a =>
      intro _ _ za hpa hza _ _
      exact ⟨za, hpa, hza, .nil za, trivial, rfl⟩
    | cons e hstep rest ih =>
      rename_i a₀ a₁ b₀
      intro ⟨he_rad, hrest_rad⟩ ⟨ha0_osc, hrest_osc⟩ za hpa hza hza_piv hinv
      -- Check whether `a₀ ∈ pivots`:
      by_cases ha0_piv : a₀ ∈ P.pivots
      · -- Pivot radial step `outNativeState a₀ → outNativeState a₁`:
        have ha1_notpiv : a₁ ∉ P.pivots := fun ha1p => by
          apply P.no_pivot_radial e he_rad
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨ha0_piv, ha1p⟩; exact ⟨ha1p, ha0_piv⟩
        have ha1_pos : 0 < P.coord a₁ := (P.coord_pos_iff a₁).mpr ha1_notpiv
        have hpiv_e : P.isPivotRadial e = true := by
          rw [P.isPivotRadial_iff]
          refine ⟨he_rad, ?_⟩
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ha0_piv; exact Or.inr ha0_piv
        have harc : P.HasArc za (P.outNativeState a₁) (.pivotRadial e) :=
          ⟨hpiv_e, hpa.symm ▸ hstep, Or.inr ⟨hpa.symm ▸ ha0_piv, hza_piv ha0_piv, ha1_pos, rfl⟩⟩
        have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
            P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.outNativeState a₁) ∧
            ∀ u ∈ rest.support, P.coord s' ≤ (P.K : ℝ) * P.coord u := by
          intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
          cases rest with
          | nil _ =>
            simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
            nlinarith [P.K_real_ge_two]
          | cons _ _ r' =>
            simp only [Multigraph.Walk.support, List.mem_cons] at hu
            rcases hu with rfl | hu'
            · nlinarith [P.K_real_ge_two]
            · exact hrest_osc.1 u hu'
        obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
          ih hrest_rad hrest_osc (P.outNativeState a₁) rfl rfl (fun _ => rfl) hinv_next
        exact ⟨zb, hpb, hzb, .cons (.pivotRadial e) harc qrest, ⟨rfl, hqmf⟩, by
          simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
      · have ha0_pos : 0 < P.coord a₀ := (P.coord_pos_iff a₀).mpr ha0_piv
        -- And `0 < P.coord a₁` because `coord a₀ ≤ K * coord a₁`!
        have ha1_pos : 0 < P.coord a₁ := by
          have := ha0_osc a₁ rest.head_mem_support
          have hKpos := P.K_real_pos
          nlinarith
        obtain ⟨s, hs_pos, hs_anc, hs_sh, hs_bound⟩ := hinv ha0_pos
        by_cases hnear : P.isNearRadial e = true
        · have hanc01 : P.compAnchor a₀ = P.compAnchor a₁ := P.compAnchor_eq_of_nearEdge hnear hstep
          -- Show `stateShell za ≤ nativeShell a₁ + 1`:
          have hsh_ge : P.stateShell za ≤ P.nativeShell a₁ + 1 := by
            have ⟨hs_lo, _⟩ := P.nativeShell_spec hs_pos
            have ⟨_, ha1_hi⟩ := P.nativeShell_spec ha1_pos
            have hbound := hs_bound a₁ (List.mem_cons_of_mem _ rest.head_mem_support)
            have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
            have ha1_lt : P.compAnchor a₁ * (P.K : ℝ) ^ (P.stateShell za) <
                P.compAnchor a₁ * (P.K : ℝ) ^ (P.nativeShell a₁ + 2) := by
              rw [← hanc01, ← hs_anc, ← hs_sh]
              have h1 : (P.K : ℝ) * P.coord a₁ < (P.K : ℝ) * (P.compAnchor s * (P.K : ℝ) ^ (P.nativeShell a₁ + 1)) := by
                rw [hs_anc, hanc01]; exact mul_lt_mul_of_pos_left ha1_hi hKpos
              have h2 : (P.K : ℝ) * (P.compAnchor s * (P.K : ℝ) ^ (P.nativeShell a₁ + 1)) =
                  P.compAnchor s * (P.K : ℝ) ^ (P.nativeShell a₁ + 2) := by rw [pow_succ]; ring
              linarith
            by_contra hgt; push Not at hgt
            have hpow : (P.K : ℝ) ^ (P.nativeShell a₁ + 2) ≤ (P.K : ℝ) ^ (P.stateShell za) :=
              pow_le_pow_right₀ (by linarith [P.K_real_ge_two]) (by omega)
            have := mul_le_mul_of_nonneg_left hpow (le_of_lt (P.compAnchor_pos ha1_pos))
            linarith
          by_cases hgt : P.stateShell za < P.nativeShell a₁
          · -- Outward near transfer `za → outNativeState a₁`!
            have harc : P.HasArc za (P.outNativeState a₁) (.nearTransfer e) :=
              ⟨hnear, hpa.symm ▸ hstep, Or.inr ⟨hza, rfl, hgt⟩⟩
            have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
                P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.outNativeState a₁) ∧
                ∀ u ∈ rest.support, P.coord s' ≤ (P.K : ℝ) * P.coord u := by
              intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
              cases rest with
              | nil _ =>
                simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
                nlinarith [P.K_real_ge_two]
              | cons _ _ r' =>
                simp only [Multigraph.Walk.support, List.mem_cons] at hu
                rcases hu with rfl | hu'
                · nlinarith [P.K_real_ge_two]
                · exact hrest_osc.1 u hu'
            obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
              ih hrest_rad hrest_osc (P.outNativeState a₁) rfl rfl (fun _ => rfl) hinv_next
            exact ⟨zb, hpb, hzb, .cons (.nearTransfer e) harc qrest, ⟨rfl, hqmf⟩, by
              simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
          · -- Intrastate outward arc `za → z₁` at shell `stateShell za`!
            have hcases : P.stateShell za = P.nativeShell a₁ ∨ P.stateShell za = P.nativeShell a₁ + 1 := by omega
            obtain ⟨z₁, hz₁_phys, hz₁_out, hz₁_sh⟩ :
                ∃ z₁ : StateVertex P, P.statePhys z₁ = a₁ ∧ P.stateIsOutward z₁ = true ∧
                  P.stateShell z₁ = P.stateShell za := by
              rcases hcases with heq | heq
              · exact ⟨P.outNativeState a₁, rfl, rfl, heq.symm⟩
              · exact ⟨P.outUpperState a₁ ha1_pos, rfl, rfl, by simp [outUpperState, stateShell, heq.symm]⟩
            have harc : P.HasArc za z₁ (.intrastate e) :=
              ⟨hnear, by rw [hpa, hz₁_phys]; exact hstep, Or.inr ⟨hza, hz₁_out, hz₁_sh.symm⟩⟩
            have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
                P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell z₁ ∧
                ∀ u ∈ rest.support, P.coord s' ≤ (P.K : ℝ) * P.coord u := fun _ =>
              ⟨s, hs_pos, hs_anc.trans hanc01, hs_sh.trans hz₁_sh.symm,
                fun u hu => hs_bound u (List.mem_cons_of_mem _ hu)⟩
            obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
              ih hrest_rad hrest_osc z₁ hz₁_phys hz₁_out
                (fun hp => absurd hp ((P.coord_pos_iff a₁).mp ha1_pos)) hinv_next
            exact ⟨zb, hpb, hzb, .cons (.intrastate e) harc qrest, ⟨rfl, hqmf⟩, by
              simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
        · -- Far positive radial edge: MUST be ascending (`K^2 * coord a₀ < coord a₁`)!
          have hnearF : P.isNearRadial e = false := Bool.eq_false_iff.mpr hnear
          have hfar : P.isFarPosRadial e = true := by
            classical
            simp only [isFarPosRadial, decide_eq_true_eq, he_rad, hnearF, true_and, and_true]
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨ha0_pos, ha1_pos⟩; exact ⟨ha1_pos, ha0_pos⟩
          have hfar_gt := ((P.isFarPosRadial_iff e).mp hfar).2.2.2
          have hbound01 := ha0_osc a₁ rest.head_mem_support
          have hasc : (P.K : ℝ) ^ 2 * P.coord a₀ < P.coord a₁ := by
            have hK2 : (P.K : ℝ) < (P.K : ℝ) ^ 2 := by nlinarith [P.K_real_ge_two]
            have hnot_desc : ¬ ((P.K : ℝ) ^ 2 * P.coord a₁ < P.coord a₀) := by nlinarith
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hfar_gt.resolve_left hnot_desc
            · exact hfar_gt.resolve_right hnot_desc
          have harc : P.HasArc za (P.outNativeState a₁) (.farTransfer e) :=
            ⟨hfar, hpa.symm ▸ hstep, Or.inr ⟨hza, rfl, by rw [hpa]; exact hasc⟩⟩
          have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
              P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.outNativeState a₁) ∧
              ∀ u ∈ rest.support, P.coord s' ≤ (P.K : ℝ) * P.coord u := by
            intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
            cases rest with
            | nil _ =>
              simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
              nlinarith [P.K_real_ge_two]
            | cons _ _ r' =>
              simp only [Multigraph.Walk.support, List.mem_cons] at hu
              rcases hu with rfl | hu'
              · nlinarith [P.K_real_ge_two]
              · exact hrest_osc.1 u hu'
          obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
            ih hrest_rad hrest_osc (P.outNativeState a₁) rfl rfl (fun _ => rfl) hinv_next
          exact ⟨zb, hpb, hzb, .cons (.farTransfer e) harc qrest, ⟨rfl, hqmf⟩, by
            simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
  refine hgen w hrad hosc (P.outNativeState x) rfl rfl (fun _ => rfl) (fun hx => ⟨x, hx, rfl, rfl, fun u hu => ?_⟩)
  cases w with
  | nil _ =>
    simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
    nlinarith [P.K_real_ge_two]
  | cons _ _ rest =>
    simp only [Multigraph.Walk.support, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · nlinarith [P.K_real_ge_two]
    · exact hosc.1 u hu'

/-- Lifting a single radial segment split at an intermediate vertex `m` into an inward prefix
and an outward suffix via a zero-cost phase switch at `m`. -/
theorem lift_radial_run {x m y : Fin G.n}
    (w₁ : G.toMultigraph.Walk x m) (w₂ : G.toMultigraph.Walk m y)
    (hr₁ : P.WalkIsRadial w₁) (hr₂ : P.WalkIsRadial w₂)
    (ho₁ : P.InwardOscBound w₁) (ho₂ : P.OutwardOscBound w₂) :
    ∃ z : StateVertex P, P.statePhys z = y ∧
      ∃ q : P.StateWalk (P.inNativeState x) z, q.isMacroFree ∧ q.len = (w₁.append w₂).len := by
  obtain ⟨zm, hpm, hzm_in, q₁, hmf₁, hlen₁⟩ := P.lift_inward_prefix w₁ hr₁ ho₁
  obtain ⟨zy, hpy, _, q₂, hmf₂, hlen₂⟩ := P.lift_outward_suffix w₂ hr₂ ho₂
  have hsw : P.HasArc zm (P.outNativeState m) .phaseSwitch := ⟨hpm, hzm_in, rfl⟩
  refine ⟨zy, hpy, q₁.append (.cons .phaseSwitch hsw q₂), ?_, ?_⟩
  · rw [StateWalk.isMacroFree_append]; exact ⟨hmf₁, rfl, hmf₂⟩
  · rw [StateWalk.len_append, StateWalk.len, arcLen, zero_add, hlen₁, hlen₂, Multigraph.Walk.len_append]

/-- **Generic Geodesic-Lifting Theorem (`radial_geodesic_lift`)**:
Suppose a physical walk `p : G.Walk s t` has the property that EVERY contiguous radial subwalk
`r` of `p` admits a split `r = r₁ ++ r₂` with `InwardOscBound r₁` and `OutwardOscBound r₂`.
Then `p` lifts to a directed state walk from `inNativeState s` to some valid copy of `t`
of the EXACT same length `p.len`! -/
theorem radial_geodesic_lift {s t : Fin G.n} (p : G.toMultigraph.Walk s t)
    (hsplit : ∀ {a b : Fin G.n} (r : G.toMultigraph.Walk a b),
      P.WalkIsRadial r →
      (∃ (p₁ : G.toMultigraph.Walk s a) (p₂ : G.toMultigraph.Walk b t),
        (p₁.append r).append p₂ = p) →
      ∃ (m : Fin G.n) (r₁ : G.toMultigraph.Walk a m) (r₂ : G.toMultigraph.Walk m b),
        r₁.append r₂ = r ∧ P.WalkIsRadial r₁ ∧ P.WalkIsRadial r₂ ∧
        P.InwardOscBound r₁ ∧ P.OutwardOscBound r₂) :
    ∃ z : StateVertex P, P.statePhys z = t ∧
      ∃ q : P.StateWalk (P.inNativeState s) z, q.len = p.len := by
  -- Decompose any walk `p` by strong induction on `p.edges` at its FIRST macro edge (if any)!
  have hassoc : ∀ {x₁ x₂ x₃ x₄ : Fin G.n} (a : G.toMultigraph.Walk x₁ x₂)
      (b : G.toMultigraph.Walk x₂ x₃) (c : G.toMultigraph.Walk x₃ x₄),
      (a.append b).append c = a.append (b.append c) := by
    intro x₁ x₂ x₃ x₄ a b c
    induction a with
    | nil _ => rfl
    | cons e h r ih => simp [Multigraph.Walk.append, ih]
  -- Helper: split any walk into a radial prefix + (either end or macro edge + suffix):
  have hdecomp : ∀ {a b : Fin G.n} (w : G.toMultigraph.Walk a b),
      (P.WalkIsRadial w) ∨
      (∃ (c d : Fin G.n) (pre : G.toMultigraph.Walk a c) (e : Fin G.m)
        (hstep : G.toMultigraph.EdgeStep c d e) (suf : G.toMultigraph.Walk d b),
        P.WalkIsRadial pre ∧ P.isMacro e = true ∧
        pre.append (.cons e hstep suf) = w ∧ suf.edges < w.edges) := by
    intro a b w
    induction w with
    | nil _ => exact Or.inl trivial
    | cons e hstep rest ih =>
      rename_i x₀ y₀ z₀
      by_cases hm : P.isMacro e = true
      · exact Or.inr ⟨x₀, y₀, .nil x₀, e, hstep, rest, trivial, hm, rfl, by simp [Multigraph.Walk.edges]⟩
      · have hrad_e : P.isMacro e = false := Bool.eq_false_iff.mpr hm
        rcases ih with hrest_rad | ⟨c, d, pre, em, hsm, suf, hpre_rad, hem, heq, hlt⟩
        · exact Or.inl ⟨hrad_e, hrest_rad⟩
        · refine Or.inr ⟨c, d, .cons e hstep pre, em, hsm, suf, ⟨hrad_e, hpre_rad⟩, hem, ?_, ?_⟩
          · simp [Multigraph.Walk.append, heq]
          · simp [Multigraph.Walk.edges]; omega
  -- Prove generalized lifting for any suffix `w` of `p` (`pref.append w = p`) by strong induction on `w.edges`:
  have hlift_suf : ∀ k {a : Fin G.n} (pref : G.toMultigraph.Walk s a) (w : G.toMultigraph.Walk a t),
      pref.append w = p → w.edges ≤ k →
      ∃ z : StateVertex P, P.statePhys z = t ∧
        ∃ q : P.StateWalk (P.inNativeState a) z, q.len = w.len := by
    intro k
    induction k with
    | zero =>
      intro a pref w _ hle
      cases w with
      | nil _ => exact ⟨P.inNativeState t, rfl, .nil _, rfl⟩
      | cons _ _ _ => simp [Multigraph.Walk.edges] at hle
    | succ k ih =>
      intro a pref w hpw hle
      rcases hdecomp w with hrad | ⟨c, d, pre, em, hsm, suf, hpre_rad, hem, hweq, hsuf_lt⟩
      · obtain ⟨m, r₁, r₂, hr_eq, hr₁, hr₂, ho₁, ho₂⟩ :=
          hsplit w hrad ⟨pref, .nil t, by
            have hnil : ∀ {u v : Fin G.n} (q : G.toMultigraph.Walk u v), q.append (.nil v) = q := by
              intro u v q; induction q with | nil _ => rfl | cons _ _ r ihr => simp [Multigraph.Walk.append, ihr]
            rw [hnil, hpw]⟩
        obtain ⟨z, hpt, q, _, hqlen⟩ := P.lift_radial_run r₁ r₂ hr₁ hr₂ ho₁ ho₂
        exact ⟨z, hpt, q, by rw [hqlen, hr_eq]⟩
      · -- Lift radial prefix `pre`, take macro reset `em` to `inNativeState d`, then recurse on `suf`!
        have hsub_pre : (pref.append pre).append (.cons em hsm suf) = p := by
          rw [hassoc, hweq, hpw]
        obtain ⟨m, r₁, r₂, hr_eq, hr₁, hr₂, ho₁, ho₂⟩ :=
          hsplit pre hpre_rad ⟨pref, .cons em hsm suf, hsub_pre⟩
        obtain ⟨zc, hpc, qpre, _, hqpre_len⟩ := P.lift_radial_run r₁ r₂ hr₁ hr₂ ho₁ ho₂
        have hmacro_arc : P.HasArc zc (P.inNativeState d) (.macroReset em) :=
          ⟨hem, hpc.symm ▸ hsm, rfl⟩
        have hpref_d : (pref.append (pre.append (.cons em hsm (.nil d)))).append suf = p := by
          have h1 : ∀ {u v w₁ : Fin G.n} (q : G.toMultigraph.Walk u v) (e : Fin G.m)
              (hs : G.toMultigraph.EdgeStep v w₁ e) (s₂ : G.toMultigraph.Walk w₁ t),
              (q.append (.cons e hs (.nil w₁))).append s₂ = q.append (.cons e hs s₂) := by
            intro u v w₁ q e hs s₂
            induction q with
            | nil _ => rfl
            | cons _ _ r ihr => simp [Multigraph.Walk.append, ihr]
          rw [hassoc, h1 pre em hsm suf, hweq, hpw]
        obtain ⟨zt, hpt, qsuf, hqsuf_len⟩ :=
          ih (pref.append (pre.append (.cons em hsm (.nil d)))) suf hpref_d (by omega)
        refine ⟨zt, hpt, qpre.append (.cons (.macroReset em) hmacro_arc qsuf), ?_⟩
        rw [StateWalk.len_append, StateWalk.len, arcLen, hqpre_len, hr_eq, hqsuf_len,
          ← hweq, Multigraph.Walk.len_append, Multigraph.Walk.len]
  exact hlift_suf p.edges (.nil s) p rfl (le_refl _)

end RadialParams

/-! ## Section 3: Local Instantiation and Lemmas 5.5, 5.6, 5.7 -/

section LocalStateGraph

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-- Local separator size `b = (L N)^4`. -/
def localB (N : ℕ) : ℕ := (L N) ^ 4

theorem localB_pos (N : ℕ) : 1 ≤ localB N := by
  unfold localB
  exact Nat.one_le_pow 4 _ (L_ge_one N)

/-- Local adjacent-shell ratio exponent `logK = Nat.clog 2 (8 * (b + 1))`. -/
def localLogK (b : ℕ) : ℕ := Nat.clog 2 (8 * (b + 1))

theorem localLogK_pos (b : ℕ) : 1 ≤ localLogK b := by
  unfold localLogK
  have : 1 < 8 * (b + 1) := by omega
  exact Nat.clog_pos (by norm_num) this

/-- `K = 2 ^ localLogK b` satisfies `8 * (b + 1) ≤ K < 16 * (b + 1)`. -/
theorem localK_bounds (b : ℕ) :
    8 * (b + 1) ≤ 2 ^ localLogK b ∧ 2 ^ localLogK b < 16 * (b + 1) := by
  unfold localLogK
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  have hpos : 0 < Nat.clog 2 (8 * (b + 1)) := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (8 * (b + 1)) - 1) < 8 * (b + 1) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have h2 : 2 ^ Nat.clog 2 (8 * (b + 1)) = 2 * 2 ^ (Nat.clog 2 (8 * (b + 1)) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (8 * (b + 1)) = (Nat.clog 2 (8 * (b + 1)) - 1) + 1 by omega, pow_succ]
    ring
  omega

/-- Local macro test on the reduced graph: an edge is macro iff it is intercell with
`w e ≤ N^3 * σ(owner u, owner v)`. -/
noncomputable def localIsMacro {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    (e : Fin (reducedGraph G T).m) : Bool := by
  classical
  let G' := reducedGraph G T
  exact decide (D.owner (G'.u e) ≠ D.owner (G'.v e) ∧
    G'.w e ≤ (G.n : ℝ) ^ 3 * D.sigma (D.owner (G'.u e)) (D.owner (G'.v e)))

theorem localIsMacro_iff {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    (e : Fin (reducedGraph G T).m) :
    localIsMacro G T D e = true ↔
      D.owner ((reducedGraph G T).u e) ≠ D.owner ((reducedGraph G T).v e) ∧
      (reducedGraph G T).w e ≤
        (G.n : ℝ) ^ 3 * D.sigma (D.owner ((reducedGraph G T).u e)) (D.owner ((reducedGraph G T).v e)) := by
  classical
  unfold localIsMacro
  simp only [decide_eq_true_eq]

/-- Local `RadialParams` on the reduced graph `reducedGraph G T` for `N > 2 * (L N)^4`. -/
noncomputable def localRadialParams
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    RadialParams (reducedGraph G T) where
  coord := D.r
  coord_nonneg := D.r_nonneg
  pivots := D.A
  coord_eq_zero_iff := D.r_eq_zero_iff
  logK := localLogK (localB G.n)
  logK_pos := localLogK_pos (localB G.n)
  isMacro := localIsMacro G T D
  no_pivot_radial := by
    intro e hrad ⟨huA, hvA⟩
    let G' := reducedGraph G T
    have huv_ne : G'.u e ≠ G'.v e := reducedGraph_no_selfLoop G T e
    have hou : D.owner (G'.u e) = G'.u e := D.owner_self_of_mem_A _ huA
    have hov : D.owner (G'.v e) = G'.v e := D.owner_self_of_mem_A _ hvA
    have hown_ne : D.owner (G'.u e) ≠ D.owner (G'.v e) := by rw [hou, hov]; exact huv_ne
    have hle_DT : G'.w e ≤ D_T (reducedSpanningTree G T) (G'.u e) (G'.v e) := by
      have h1 := reducedGraph_w_le_D_T G T e
      have h2 := reducedSpanningTree_D_T G T (G'.u e) (G'.v e)
      exact h2.symm ▸ h1
    have hup := D.edge_le_of_le_D_T hle_DT
    have hru : D.r (G'.u e) = 0 := (D.r_eq_zero_iff _).mpr huA
    have hrv : D.r (G'.v e) = 0 := (D.r_eq_zero_iff _).mpr hvA
    rw [hru, hrv, add_zero, mul_zero, zero_add] at hup
    have hN1 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast G.n_pos
    have hsig_nn : 0 ≤ D.sigma (D.owner (G'.u e)) (D.owner (G'.v e)) := D.sigma_nonneg _ _
    have hN_le : (G.n : ℝ) ≤ (G.n : ℝ) ^ 3 := by
      have hN2 : (G.n : ℝ) ≤ (G.n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hmac : localIsMacro G T D e = true :=
      (localIsMacro_iff G T D e).mpr ⟨hown_ne, hup.trans (mul_le_mul_of_nonneg_right hN_le hsig_nn)⟩
    rw [hmac] at hrad; exact Bool.noConfusion hrad

/-- Every deleted corridor cut edge is a local macro edge. -/
theorem local_cutEdge_isMacro
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {e : Fin (reducedGraph G T).m} (he : e ∈ D.cutEdges) :
    localIsMacro G T D e = true := by
  obtain ⟨p, hpA, q, hqA, hpq, _, he_w, hor⟩ := D.corridor_cut_spec e he
  rw [localIsMacro_iff]
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast G.n_pos
  have h13 : (1 : ℝ) ≤ (G.n : ℝ) ^ 3 := one_le_pow₀ hN1
  rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · refine ⟨by rw [hu, hv]; exact hpq, ?_⟩
    rw [hu, hv]; change (reducedGraph G T).w e ≤ (G.n : ℝ) ^ 3 * b_T (reducedSpanningTree G T) p q
    rw [← he_w]; nlinarith [(reducedGraph G T).w_pos e]
  · refine ⟨by rw [hu, hv]; exact hpq.symm, ?_⟩
    rw [hu, hv]; change (reducedGraph G T).w e ≤ (G.n : ℝ) ^ 3 * b_T (reducedSpanningTree G T) q p
    rw [b_T_comm, ← he_w]; nlinarith [(reducedGraph G T).w_pos e]

/-- **Local Radial Edge Bound**: For `N > 2 * (L N)^4`, every local radial edge `e`
connecting `x` and `y` in `reducedGraph G T` obeys `w e ≤ 3 * h * max r_x r_y`. -/
theorem local_radial_edge_le (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {x y : Fin (reducedGraph G T).n} {e : Fin (reducedGraph G T).m}
    (hstep : (reducedGraph G T).toMultigraph.EdgeStep x y e)
    (hrad : localIsMacro G T D e = false) :
    (reducedGraph G T).w e ≤ 3 * (D.h : ℝ) * max (D.r x) (D.r y) := by
  let G' := reducedGraph G T
  have hle_DT : G'.w e ≤ D_T (reducedSpanningTree G T) x y := by
    have h1 := reducedGraph_w_le_D_T G T e
    have h2 := reducedSpanningTree_D_T G T (G'.u e) (G'.v e)
    have h1' : G'.w e ≤ D_T (reducedSpanningTree G T) (G'.u e) (G'.v e) := h2.symm ▸ h1
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1'
    · rw [D_T_comm]; exact h1'
  have hup := D.edge_le_of_le_D_T hle_DT
  have hr_sum : D.r x + D.r y ≤ 2 * max (D.r x) (D.r y) := by
    linarith [le_max_left (D.r x) (D.r y), le_max_right (D.r x) (D.r y)]
  have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hN32R : (32 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hN32
  by_cases hsame : D.owner x = D.owner y
  · rw [hsame, D.sigma_self, mul_zero, add_zero] at hup
    have hnn : 0 ≤ max (D.r x) (D.r y) := le_trans (D.r_nonneg x) (le_max_left _ _)
    nlinarith
  · have hgt : (G.n : ℝ) ^ 3 * D.sigma (D.owner x) (D.owner y) < G'.w e := by
      by_contra hle
      push Not at hle
      have hmac : localIsMacro G T D e = true := by
        rw [localIsMacro_iff]
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hsame, hle⟩
        · exact ⟨Ne.symm hsame, by rwa [D.sigma_comm]⟩
      rw [hmac] at hrad; exact Bool.noConfusion hrad
    have hsig_nn : 0 ≤ D.sigma (D.owner x) (D.owner y) := D.sigma_nonneg _ _
    have h3N : 3 * (G.n : ℝ) ≤ (G.n : ℝ) ^ 3 := by
      have hN2 : 3 ≤ (G.n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hNsig : 3 * ((G.n : ℝ) * D.sigma (D.owner x) (D.owner y)) ≤ G'.w e := by nlinarith
    have h2 : G'.w e ≤ 2 * (D.h : ℝ) * max (D.r x) (D.r y) + G'.w e / 3 := by
      have : (G'.n : ℝ) = (G.n : ℝ) := rfl
      nlinarith
    linarith

/-- Maximum vertex radius and edge weight along a physical walk in `reducedGraph G T`. -/
noncomputable def walkMaxRE {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b) :
    ∀ {x y : Fin (reducedGraph G T).n}, (reducedGraph G T).toMultigraph.Walk x y → ℝ
  | x, _, .nil _ => D.r x
  | x, _, .cons e _ rest => max (D.r x) (max ((reducedGraph G T).w e) (walkMaxRE D rest))

theorem walkMaxRE_ge_r {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    {x y : Fin (reducedGraph G T).n} (w : (reducedGraph G T).toMultigraph.Walk x y)
    {z : Fin (reducedGraph G T).n} (hz : z ∈ w.support) :
    D.r z ≤ walkMaxRE G T D w := by
  induction w with
  | nil a =>
    simp only [Multigraph.Walk.support, List.mem_singleton] at hz
    rw [hz]; exact le_refl _
  | cons e _ rest ih =>
    rename_i a₀ b₀ c₀
    simp only [Multigraph.Walk.support, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact le_max_left _ _
    · exact le_trans (ih hz') (le_trans (le_max_right _ _) (le_max_right _ _))

theorem walkMaxRE_ge_w {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    {x y : Fin (reducedGraph G T).n} (w : (reducedGraph G T).toMultigraph.Walk x y)
    {e : Fin (reducedGraph G T).m} (he : e ∈ w.edgeList) :
    (reducedGraph G T).w e ≤ walkMaxRE G T D w := by
  induction w with
  | nil _ => simp only [Multigraph.Walk.edgeList] at he; cases he
  | cons e' _ rest ih =>
    simp only [Multigraph.Walk.edgeList, List.mem_cons] at he
    rcases he with rfl | he'
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (ih he') (le_trans (le_max_right _ _) (le_max_right _ _))

theorem walkMaxRE_attained {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    {x y : Fin (reducedGraph G T).n} (w : (reducedGraph G T).toMultigraph.Walk x y) :
    (∃ z ∈ w.support, D.r z = walkMaxRE G T D w) ∨
    (∃ e ∈ w.edgeList, (reducedGraph G T).w e = walkMaxRE G T D w) := by
  induction w with
  | nil a => exact Or.inl ⟨a, List.mem_singleton.mpr rfl, rfl⟩
  | cons e hstep rest ih =>
    rename_i a₀ b₀ c₀
    simp only [walkMaxRE]
    rcases le_total (D.r a₀) (max ((reducedGraph G T).w e) (walkMaxRE G T D rest)) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total ((reducedGraph G T).w e) (walkMaxRE G T D rest) with h2 | h2
      · rw [max_eq_right h2]
        rcases ih with ⟨z, hz, heq⟩ | ⟨f, hf, heq⟩
        · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, heq⟩
        · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, heq⟩
      · rw [max_eq_left h2]
        exact Or.inr ⟨e, List.mem_cons_self, rfl⟩
    · rw [max_eq_left h1]
      exact Or.inl ⟨a₀, List.mem_cons_self, rfl⟩

/-- **Lemma 5.5 (`lem:nopeak` — A forbidden excursion)**:
On a contiguous radial segment `w` of a shortest path in `reducedGraph G T` (`N > 2 * (L N)^4`,
MST `T`), let `M = walkMaxRE w > 0`. Its two endpoint radii cannot both be `≤ M / K`. -/
theorem local_nopeak (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {u v : Fin (reducedGraph G T).n} (w : (reducedGraph G T).toMultigraph.Walk u v)
    (hgeo : ∀ q : (reducedGraph G T).toMultigraph.Walk u v, w.len ≤ q.len)
    (hrad : (localRadialParams G T D).WalkIsRadial w)
    (hMpos : 0 < walkMaxRE G T D w) :
    ¬ (D.r u ≤ walkMaxRE G T D w / ((localRadialParams G T D).K : ℝ) ∧
       D.r v ≤ walkMaxRE G T D w / ((localRadialParams G T D).K : ℝ)) := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  let P := localRadialParams G T D
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  set M := walkMaxRE G T D w
  rintro ⟨hru, hrv⟩
  have hK8h : (8 * (D.h : ℝ)) ≤ (P.K : ℝ) := by
    have := (localK_bounds (localB G.n)).1
    change 8 * ((localB G.n + 1 : ℕ) : ℝ) ≤ ((2 ^ localLogK (localB G.n) : ℕ) : ℝ)
    exact_mod_cast this
  have hh_ge2 : (2 : ℝ) ≤ (D.h : ℝ) := by
    change (2 : ℝ) ≤ ((localB G.n + 1 : ℕ) : ℝ)
    have := localB_pos G.n; exact_mod_cast (by omega : 2 ≤ localB G.n + 1)
  have hK_ge16 : (16 : ℝ) ≤ (P.K : ℝ) := by linarith
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hN32R : (32 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hN32
  -- Step 1: Lower bound `M ≤ w.len`:
  have hM_le_len : M ≤ w.len := by
    rcases walkMaxRE_attained G T D w with ⟨z, hz, hrz⟩ | ⟨e, he, hwe⟩
    · -- `D.r z = M`, while `D.r u ≤ M / K < M`, so along `w` there is an edge where `D.r` changes to `M`!
      have hru_lt : D.r u < M := by
        have : M / (P.K : ℝ) < M := by rw [div_lt_iff₀ P.K_real_pos]; nlinarith
        linarith
      have hex_step' : ∀ {a c : Fin G'.n} (p : G'.toMultigraph.Walk a c),
          D.r a ≠ M → (∃ z ∈ p.support, D.r z = M) →
          ∃ (x₁ x₂ : Fin G'.n) (e : Fin G'.m),
            G'.toMultigraph.EdgeStep x₁ x₂ e ∧ e ∈ p.edgeList ∧ D.r x₁ ≠ D.r x₂ ∧ D.r x₂ = M := by
        intro a c p
        induction p with
        | nil a =>
          intro ha ⟨z, hz, hrz⟩
          simp only [Multigraph.Walk.support, List.mem_singleton] at hz
          subst hz; exact absurd hrz ha
        | cons e hstep rest ih =>
          rename_i a₀ b₀ c₀
          intro ha0 ⟨z, hz, hrz⟩
          by_cases hb0 : D.r b₀ = M
          · exact ⟨a₀, b₀, e, hstep, List.mem_cons_self, by intro h; exact ha0 (h.trans hb0), hb0⟩
          · have hz' : z ∈ rest.support := by
              simp only [Multigraph.Walk.support, List.mem_cons] at hz
              rcases hz with rfl | h'; exact absurd hrz ha0; exact h'
            obtain ⟨x₁, x₂, f, hsf, hfm, hne, hr2⟩ := ih hb0 ⟨z, hz', hrz⟩
            exact ⟨x₁, x₂, f, hsf, List.mem_cons_of_mem _ hfm, hne, hr2⟩
      obtain ⟨x₁, x₂, e, hstep, hem, hne, hr2⟩ := hex_step' w (ne_of_lt hru_lt) ⟨z, hz, hrz⟩
      have hle_e := (D.diff_r_bounds hmst' hstep hne).2
      rw [hr2] at hle_e
      exact hle_e.trans ((walk_w_le_maxEdge_of_mem_edgeList w hem).trans w.maxEdge_le_len)
    · calc M = G'.w e := hwe.symm
        _ ≤ w.maxEdge := walk_w_le_maxEdge_of_mem_edgeList w he
        _ ≤ w.len := w.maxEdge_le_len
  -- Step 2: Upper bound `D.sigma (D.owner u) (D.owner v) ≤ M / N^3`:
  have hsig_le : D.sigma (D.owner u) (D.owner v) ≤ M / (G.n : ℝ) ^ 3 := by
    have haux : ∀ {a c : Fin G'.n} (p : G'.toMultigraph.Walk a c),
        P.WalkIsRadial p → (∀ e ∈ p.edgeList, G'.w e ≤ M) →
        D.sigma (D.owner a) (D.owner c) ≤ M / (G.n : ℝ) ^ 3 := by
      intro a c p
      induction p with
      | nil a =>
        intro _ _; rw [D.sigma_self]; exact div_nonneg (le_of_lt hMpos) (by positivity)
      | cons e hstep rest ih =>
        rename_i a₀ b₀ c₀
        intro ⟨he_rad, hrest_rad⟩ hwe
        have hrest := ih hrest_rad (fun f hf => hwe f (List.mem_cons_of_mem _ hf))
        have hstep_sig : D.sigma (D.owner a₀) (D.owner b₀) ≤ M / (G.n : ℝ) ^ 3 := by
          by_cases hsame : D.owner a₀ = D.owner b₀
          · rw [hsame, D.sigma_self]; exact div_nonneg (le_of_lt hMpos) (by positivity)
          · have hgt : (G.n : ℝ) ^ 3 * D.sigma (D.owner a₀) (D.owner b₀) < G'.w e := by
              by_contra hle; push Not at hle
              have hmac : localIsMacro G T D e = true := by
                rw [localIsMacro_iff]
                rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hsame, hle⟩
                · exact ⟨Ne.symm hsame, by rwa [D.sigma_comm]⟩
              change localIsMacro G T D e = false at he_rad
              rw [hmac] at he_rad; exact Bool.noConfusion he_rad
            have hleM := hwe e List.mem_cons_self
            rw [le_div_iff₀ (by positivity)]
            nlinarith
        exact (D.sigma_triangle (D.owner a₀) (D.owner b₀) (D.owner c₀)).trans (max_le hstep_sig hrest)
    exact haux w hrad (fun e he => walkMaxRE_ge_w G T D w he)
  -- Step 3: Route through `owner u` and `owner v` in `T'`:
  let route : G'.toMultigraph.Walk u v :=
    ((treePath T' u (D.owner u)).append (treePath T' (D.owner u) (D.owner v))).append
      (treePath T' (D.owner v) v)
  have hroute_len : route.len = D.R u + D_T T' (D.owner u) (D.owner v) + D.R v := by
    simp only [route, Multigraph.Walk.len_append,OwnerDecomp.R_eq]
    change D_T T' u (D.owner u) + D_T T' (D.owner u) (D.owner v) + D_T T' (D.owner v) v =
      D_T T' u (D.owner u) + D_T T' (D.owner u) (D.owner v) + D_T T' v (D.owner v)
    rw [D_T_comm T' (D.owner v) v]
  have hRu : D.R u ≤ (D.h : ℝ) * (M / (P.K : ℝ)) :=
    (D.R_le_h_mul_r u).trans (mul_le_mul_of_nonneg_left hru (Nat.cast_nonneg _))
  have hRv : D.R v ≤ (D.h : ℝ) * (M / (P.K : ℝ)) :=
    (D.R_le_h_mul_r v).trans (mul_le_mul_of_nonneg_left hrv (Nat.cast_nonneg _))
  have hspokes : D.R u + D.R v ≤ M / 4 := by
    have hmul : (D.h : ℝ) * (M / (P.K : ℝ)) ≤ M / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ P.K_real_pos (by norm_num)]
      nlinarith
    linarith
  have hpiv : D_T T' (D.owner u) (D.owner v) ≤ M / 1024 := by
    have h1 := D_T_le_n_mul_b_T T' (D.owner u) (D.owner v)
    have h2 : (G'.n : ℝ) * D.sigma (D.owner u) (D.owner v) ≤ (G.n : ℝ) * (M / (G.n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hsig_le (Nat.cast_nonneg _)
    have h3 : (G.n : ℝ) * (M / (G.n : ℝ) ^ 3) = M / (G.n : ℝ) ^ 2 := by
      have hNpos : (G.n : ℝ) ≠ 0 := by linarith
      field_simp
    have h4 : M / (G.n : ℝ) ^ 2 ≤ M / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : (1024 : ℝ) ≤ (G.n : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact (h1.trans h2).trans (by rw [h3]; exact h4)
  have hopt := hgeo route
  linarith

/-- Helper: every contiguous subwalk of a geodesic is a geodesic. -/
theorem geodesic_subwalk {G : Multigraph} {s t a b : Fin G.n}
    {p : G.Walk s t} (hgeo : ∀ q : G.Walk s t, p.len ≤ q.len)
    {p₁ : G.Walk s a} {r : G.Walk a b} {p₂ : G.Walk b t}
    (heq : (p₁.append r).append p₂ = p) :
    ∀ q : G.Walk a b, r.len ≤ q.len := by
  intro q
  have h1 := hgeo ((p₁.append q).append p₂)
  rw [← heq] at h1
  simp only [Multigraph.Walk.len_append] at h1
  linarith

/-- Helper: reversing a geodesic gives a geodesic. -/
theorem geodesic_reverse {G : Multigraph} {a b : Fin G.n}
    {p : G.Walk a b} (hgeo : ∀ q : G.Walk a b, p.len ≤ q.len) :
    ∀ q : G.Walk b a, p.reverse.len ≤ q.len := by
  intro q
  rw [p.len_reverse]
  have := hgeo q.reverse
  rwa [q.len_reverse] at this

theorem walkIsRadial_reverse {G : PosGraph} (P : RadialParams G)
    {a b : Fin G.n} (p : G.toMultigraph.Walk a b)
    (hp : P.WalkIsRadial p) : P.WalkIsRadial p.reverse := by
  induction p with
  | nil _ => exact trivial
  | cons e hstep rest ih =>
    rw [Multigraph.Walk.reverse, P.walkIsRadial_append]
    exact ⟨ih hp.2, hp.1, trivial⟩

/-- **Lemma 5.6 (`lem:coarsepeak`)**:
Split any contiguous radial run `r` of a shortest path in `reducedGraph G T` at a vertex `m`
of minimum radius `D.r`. Then the prefix `r₁ : u → m` obeys `InwardOscBound` (`r_b ≤ K * r_a`)
and the suffix `r₂ : m → v` obeys `OutwardOscBound` (`r_a ≤ K * r_b`). -/
theorem local_coarsepeak (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {u v : Fin (reducedGraph G T).n} (r : (reducedGraph G T).toMultigraph.Walk u v)
    (hgeo : ∀ q : (reducedGraph G T).toMultigraph.Walk u v, r.len ≤ q.len)
    (hrad : (localRadialParams G T D).WalkIsRadial r) :
    ∃ (m : Fin (reducedGraph G T).n) (r₁ : (reducedGraph G T).toMultigraph.Walk u m)
      (r₂ : (reducedGraph G T).toMultigraph.Walk m v),
      r₁.append r₂ = r ∧
      (localRadialParams G T D).WalkIsRadial r₁ ∧
      (localRadialParams G T D).WalkIsRadial r₂ ∧
      (localRadialParams G T D).InwardOscBound r₁ ∧
      (localRadialParams G T D).OutwardOscBound r₂ := by
  classical
  let G' := reducedGraph G T
  let P := localRadialParams G T D
  -- Choose `m ∈ r.support` minimizing `D.r`:
  have hne : r.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr r.head_mem_support⟩
  obtain ⟨m, hm_fin, hm_min⟩ := r.support.toFinset.exists_min_image D.r hne
  have hm_sup : m ∈ r.support := List.mem_toFinset.mp hm_fin
  let r₁ := walkPrefixTo r m hm_sup
  let r₂ := r.suffixFrom m hm_sup
  have hsp : r₁.append r₂ = r := walkPrefixTo_append_suffixFrom r m hm_sup
  have ⟨hr₁, hr₂⟩ := (P.walkIsRadial_append r₁ r₂).mp (hsp.symm ▸ hrad)
  have hm_le : ∀ z ∈ r.support, D.r m ≤ D.r z := fun z hz => hm_min z (List.mem_toFinset.mpr hz)
  -- Helper: any radial geodesic `p : a → b` ending at a minimum-radius vertex obeys `InwardOscBound p`!
  have hinward : ∀ {a b : Fin G'.n} (p : G'.toMultigraph.Walk a b),
      (∀ q : G'.toMultigraph.Walk a b, p.len ≤ q.len) →
      P.WalkIsRadial p → (∀ z ∈ p.support, D.r b ≤ D.r z) → P.InwardOscBound p := by
    intro a b p
    induction p with
    | nil _ => intro _ _ _; trivial
    | cons e hstep rest ih =>
      rename_i a₀ b₀ c₀
      intro hpg ⟨he, hrr⟩ hmin
      have hrest_geo : ∀ q : G'.toMultigraph.Walk b₀ c₀, rest.len ≤ q.len := fun q => by
        have := hpg (.cons e hstep q)
        simp only [Multigraph.Walk.len] at this; linarith
      refine ⟨fun z hz => ?_, ih hrest_geo hrr (fun z hz => hmin z (List.mem_cons_of_mem _ hz))⟩
      by_contra hgt
      push Not at hgt
      change (P.K : ℝ) * D.r a₀ < D.r z at hgt
      have hM_ge : D.r z ≤ walkMaxRE G T D (.cons e hstep rest) :=
        walkMaxRE_ge_r G T D (.cons e hstep rest) (List.mem_cons_of_mem _ hz)
      have hMpos : 0 < walkMaxRE G T D (.cons e hstep rest) := by
        have := D.r_nonneg a₀
        have := P.K_real_pos
        nlinarith
      have ha0_le : D.r a₀ ≤ walkMaxRE G T D (.cons e hstep rest) / (P.K : ℝ) := by
        rw [le_div_iff₀ P.K_real_pos]; nlinarith
      have hc0_le : D.r c₀ ≤ walkMaxRE G T D (.cons e hstep rest) / (P.K : ℝ) :=
        (hmin a₀ List.mem_cons_self).trans ha0_le
      exact local_nopeak G T hmst hN D (.cons e hstep rest) hpg ⟨he, hrr⟩ hMpos ⟨ha0_le, hc0_le⟩
  -- Apply `hinward` to `r₁`:
  have hgeo₁ : ∀ q : G'.toMultigraph.Walk u m, r₁.len ≤ q.len :=
    geodesic_subwalk hgeo (show ((@Multigraph.Walk.nil G'.toMultigraph u).append r₁).append r₂ = r from hsp)
  have hmin₁ : ∀ z ∈ r₁.support, D.r m ≤ D.r z := fun z hz =>
    hm_le z (by rw [← hsp, walk_support_append_mem]; exact Or.inl hz)
  have ho₁ : P.InwardOscBound r₁ := hinward r₁ hgeo₁ hr₁ hmin₁
  -- For `r₂`, apply `hinward` to `r₂.reverse : v → m`, then translate back to `OutwardOscBound r₂`!
  have hgeo₂ : ∀ q : G'.toMultigraph.Walk m v, r₂.len ≤ q.len := by
    have hnil : ∀ {x y : Fin G'.n} (q : G'.toMultigraph.Walk x y),
        q.append (@Multigraph.Walk.nil G'.toMultigraph y) = q := by
      intro x y q; induction q with | nil _ => rfl | cons _ _ s ihs => simp [Multigraph.Walk.append, ihs]
    exact geodesic_subwalk hgeo (by rw [hnil, hsp])
  have hgeo₂_rev : ∀ q : G'.toMultigraph.Walk v m, r₂.reverse.len ≤ q.len :=
    geodesic_reverse hgeo₂
  have hmin₂_rev : ∀ z ∈ r₂.reverse.support, D.r m ≤ D.r z := fun z hz => by
    rw [walk_support_reverse_mem] at hz
    exact hm_le z (by rw [← hsp, walk_support_append_mem]; exact Or.inr hz)
  have ho₂_rev : P.InwardOscBound r₂.reverse :=
    hinward r₂.reverse hgeo₂_rev (walkIsRadial_reverse P r₂ hr₂) hmin₂_rev
  -- Translate `InwardOscBound p.reverse → OutwardOscBound p`!
  have hrev_to_out : ∀ {a b : Fin G'.n} (p : G'.toMultigraph.Walk a b),
      P.InwardOscBound p.reverse → P.OutwardOscBound p := by
    have hsplit_inw : ∀ {x y z : Fin G'.n} (p : G'.toMultigraph.Walk x y) (q : G'.toMultigraph.Walk y z),
        P.InwardOscBound (p.append q) →
        P.InwardOscBound p ∧ ∀ a ∈ p.support, ∀ c ∈ q.support, P.coord c ≤ (P.K : ℝ) * P.coord a := by
      intro x y z p q
      induction p with
      | nil x =>
        intro hq
        refine ⟨trivial, fun a ha c hc => ?_⟩
        simp only [Multigraph.Walk.support, List.mem_singleton] at ha; subst ha
        cases q with
        | nil _ =>
          simp only [Multigraph.Walk.support, List.mem_singleton] at hc; subst hc
          nlinarith [P.K_real_ge_two, P.coord_nonneg c]
        | cons _ _ r' =>
          simp only [Multigraph.Walk.support, List.mem_cons] at hc
          rcases hc with rfl | hc'
          · nlinarith [P.K_real_ge_two, P.coord_nonneg c]
          · exact hq.1 c hc'
      | cons e hst rest ih =>
        rename_i x₀ y₀ z₀
        intro hcons
        obtain ⟨hih_inw, hih_cross⟩ := ih q hcons.2
        refine ⟨⟨fun c hc => hcons.1 c ((walk_support_append_mem rest q c).mpr (Or.inl hc)), hih_inw⟩,
          fun a ha c hc => ?_⟩
        simp only [Multigraph.Walk.support, List.mem_cons] at ha
        rcases ha with rfl | har
        · exact hcons.1 c ((walk_support_append_mem rest q c).mpr (Or.inr hc))
        · exact hih_cross a har c hc
    intro a b p
    induction p with
    | nil _ => intro _; trivial
    | cons e hstep rest ih =>
      rename_i a₀ b₀ c₀
      intro hrev
      rw [Multigraph.Walk.reverse] at hrev
      obtain ⟨hrest_rev, hcross⟩ := hsplit_inw rest.reverse (.cons e (G'.toMultigraph.edgeStep_symm hstep) (.nil a₀)) hrev
      refine ⟨fun z hz => ?_, ih hrest_rev⟩
      have hz_rev : z ∈ rest.reverse.support := (walk_support_reverse_mem rest z).mpr hz
      have ha_mem : a₀ ∈ (Multigraph.Walk.cons e (G'.toMultigraph.edgeStep_symm hstep) (.nil a₀)).support :=
        List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      exact hcross z hz_rev a₀ ha_mem
  exact ⟨m, r₁, r₂, hsp, hr₁, hr₂, ho₁, hrev_to_out r₂ ho₂_rev⟩

/-- **Lemma 5.7 (`lem:lift`)**:
For `N > 2 * (L N)^4`, the local radial state representation on `reducedGraph G T` has:
1. `≤ 4 * N` states and `≤ 8 * m + 2 * N` directed arcs;
2. exact realization of every physical geodesic from its native inward entry copy, with
   no underestimates (so minimum state distance over copies of `t` equals `G.dist s t`);
3. an acyclic macro-free block quotient (`blockQuotient_isDAG`). -/
theorem local_state_graph_lift (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    let P := localRadialParams G T D
    Fintype.card (RadialParams.StateVertex P) ≤ 4 * G.n ∧
    P.blockQuotientDigraph.IsDAG ∧
    (∀ (s t : Fin (reducedGraph G T).n) (p : (reducedGraph G T).toMultigraph.Walk s t),
      (∀ q : (reducedGraph G T).toMultigraph.Walk s t, p.len ≤ q.len) →
      ∃ z : RadialParams.StateVertex P, P.statePhys z = t ∧
        ∃ q : P.StateWalk (P.inNativeState s) z, q.len = p.len) ∧
    (∀ (s t : Fin (reducedGraph G T).n) (z : RadialParams.StateVertex P), P.statePhys z = t →
      ∀ q : P.StateWalk (P.inNativeState s) z,
        G.toMultigraph.dist s t ≤ (q.len : WithTop ℝ)) := by
  let P := localRadialParams G T D
  refine ⟨P.card_stateVertex_le, P.blockQuotient_isDAG, ?_, ?_⟩
  · intro s t p hgeo
    exact P.radial_geodesic_lift p fun r hrad ⟨p₁, p₂, heq⟩ =>
      local_coarsepeak G T hmst hN D r (geodesic_subwalk hgeo heq) hrad
  · intro s t z hpt q
    rw [← reducedGraph_dist_eq G T s t]
    have hp := (reducedGraph G T).toMultigraph.dist_le_walk q.project
    rw [q.project_len] at hp
    change (reducedGraph G T).toMultigraph.dist s (P.statePhys z) ≤ (q.len : WithTop ℝ) at hp
    rw [hpt] at hp
    exact hp

/-- Constructive build of the local radial state graph in `Comp`, running in
`O(m + N * (1 + Nat.clog 2 K))` = `O(m + N * (1 + Nat.clog 2 (L N + 2)))` deterministic ops. -/
noncomputable def buildLocalStateGraph
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    Comp (RadialParams (reducedGraph G T)) :=
  let P := localRadialParams G T D
  -- 1. Compute `N^3 * σ` for each pivot-tree corridor via `3 * clog 2 (N + 1)` binary-expansion additions (`O(|A| * log N)`).
  Comp.bind (Comp.emitN .realAdd (6 * D.A.card * (1 + L G.n)) ()) fun _ =>
    -- 2. Classify all `m` edges (macro vs near vs far vs pivot) and precompute `K^2 * r_v` (`O(m + N * logK)`).
    Comp.bind (Comp.emitN .realAdd (2 * G.n * P.logK) ()) fun _ =>
      Comp.bind (Comp.emitN .realCompare (4 * G.m + 4 * G.n) ()) fun _ =>
        -- 3. Near spanning forest, native shell caching, and emitting the `≤ 4N` states and `≤ 8m + 2N` arcs (`O(m + N * logK)`).
        Comp.bind (Comp.emitN .arrayWrite (16 * G.m + 16 * G.n + 4 * G.n * P.logK) ()) fun _ =>
          Comp.pure P

theorem buildLocalStateGraph_val
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (buildLocalStateGraph G T D).val = localRadialParams G T D := rfl

/-- Deterministic cost bound for `buildLocalStateGraph`:
`O(m + N * log K)` = `O(m + N * (1 + Nat.clog 2 (L N + 2)))` operations when `N > 2 * (L N)^4`. -/
theorem buildLocalStateGraph_cost_le (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (buildLocalStateGraph G T D).cost ≤
      20 * G.m + 50 * G.n * (1 + localLogK (localB G.n)) := by
  unfold buildLocalStateGraph
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost]
  -- Bound `|A| * (1 + L N) ≤ 2 * (1 + N / (L N)^4) * (1 + L N) ≤ 6 * N`!
  have hA := D.A_card_le
  have hLpos : 1 ≤ L G.n := L_ge_one G.n
  have hL4_pos : 1 ≤ (L G.n) ^ 4 := Nat.one_le_pow 4 _ hLpos
  have h1L_le_L4 : 1 + L G.n ≤ 2 * (L G.n) ^ 4 := by
    have : L G.n ≤ (L G.n) ^ 4 := Nat.le_self_pow (by norm_num) (L G.n)
    omega
  have hA_mul : D.A.card * (1 + L G.n) ≤ 6 * G.n := by
    have hdiv : (G.n / (L G.n) ^ 4) * (L G.n) ^ 4 ≤ G.n := Nat.div_mul_le_self G.n ((L G.n) ^ 4)
    have hA' : D.A.card ≤ 2 + 2 * (G.n / (L G.n) ^ 4) := by
      change D.A.card ≤ 2 * (1 + G.n / (L G.n) ^ 4) at hA; omega
    calc D.A.card * (1 + L G.n)
        ≤ (2 + 2 * (G.n / (L G.n) ^ 4)) * (2 * (L G.n) ^ 4) := Nat.mul_le_mul hA' h1L_le_L4
      _ = 2 * (2 * (L G.n) ^ 4) + 4 * ((G.n / (L G.n) ^ 4) * (L G.n) ^ 4) := by ring
      _ ≤ 2 * G.n + 4 * G.n := by omega
      _ = 6 * G.n := by ring
  have hlogK_pos : 1 ≤ localLogK (localB G.n) := localLogK_pos (localB G.n)
  change 6 * D.A.card * (1 + L G.n) + (2 * G.n * localLogK (localB G.n) +
    (4 * G.m + 4 * G.n + (16 * G.m + 16 * G.n + 4 * G.n * localLogK (localB G.n) + 0))) ≤ _
  have h6 : 6 * D.A.card * (1 + L G.n) = 6 * (D.A.card * (1 + L G.n)) := by ring
  nlinarith

/-- Expressing `localLogK (localB N) = O(log log (N + 4))`:
`1 + localLogK (localB N) ≤ 6 + 4 * Nat.clog 2 (L N + 2)`. -/
theorem localLogK_le_clog_L (N : ℕ) :
    1 + localLogK (localB N) ≤ 6 + 4 * Nat.clog 2 (L N + 2) := by
  unfold localLogK localB
  have hL : 1 ≤ L N := L_ge_one N
  have h1 : 8 * ((L N) ^ 4 + 1) ≤ 16 * (L N + 2) ^ 4 := by
    have : (L N) ^ 4 ≤ (L N + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have : 1 ≤ (L N + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    omega
  have h2 : (L N + 2) ^ 4 ≤ (2 ^ Nat.clog 2 (L N + 2)) ^ 4 :=
    Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) (L N + 2)) 4
  have h3 : 16 * (2 ^ Nat.clog 2 (L N + 2)) ^ 4 = 2 ^ (4 + 4 * Nat.clog 2 (L N + 2)) := by
    rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, mul_comm 4]
  have h4 : 8 * ((L N) ^ 4 + 1) ≤ 2 ^ (4 + 4 * Nat.clog 2 (L N + 2)) := by
    calc 8 * ((L N) ^ 4 + 1) ≤ 16 * (L N + 2) ^ 4 := h1
      _ ≤ 16 * (2 ^ Nat.clog 2 (L N + 2)) ^ 4 := Nat.mul_le_mul_left 16 h2
      _ = 2 ^ (4 + 4 * Nat.clog 2 (L N + 2)) := h3
  have h5 : Nat.clog 2 (8 * ((L N) ^ 4 + 1)) ≤ 4 + 4 * Nat.clog 2 (L N + 2) :=
    Nat.clog_le_of_le_pow h4
  omega

end LocalStateGraph

end SSSP.Local
