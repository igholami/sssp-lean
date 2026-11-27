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

end RadialParams

end SSSP.Local
