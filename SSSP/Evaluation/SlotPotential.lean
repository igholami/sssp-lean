import SSSP.Evaluation.SlotInvariants

/-!
# Amortized Potential, Ghost State, ClipEnv, and Alignment Helpers
-/

set_option autoImplicit false

namespace SSSP.Evaluation

open SSSP.Model SSSP.Primitives

/-- Per-event amortized charging constant (`≥ 15110` for `splitRunAt` + `queryRunMin` + `checkDue`). -/
noncomputable def evalC0 : ℝ := 20000 * (treeQueryOverhead : ℝ)

theorem evalC0_ge : (20000 : ℝ) ≤ evalC0 := by
  have hk : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
  unfold evalC0
  linarith

theorem evalC0_pos : (0 : ℝ) < evalC0 := by linarith [evalC0_ge]

/-- Number of nominal slots of width `nu` from `lo` needed to cover `hi`. -/
noncomputable def slotsLeft (lo hi nu : ℝ) : ℕ :=
  if hi < lo then 0 else Nat.floor ((hi - lo) / nu) + 1

/-- Remaining visits to a slot-indexed object (up to 2 per nominal slot, minus 1 if already clipped). -/
noncomputable def remVisits (lo hi nu : ℝ) (clipped : Bool) : ℕ :=
  2 * slotsLeft lo hi nu - (if clipped then 1 else 0)

theorem slotsLeft_pos {lo hi nu : ℝ} (hle : lo ≤ hi) :
    1 ≤ slotsLeft lo hi nu := by
  unfold slotsLeft
  rw [if_neg (not_lt.mpr hle)]
  omega

theorem slotsLeft_step {lo hi nu : ℝ} (hnu : 0 < nu) (hle : lo ≤ hi) :
    slotsLeft (lo + nu) hi nu + 1 = slotsLeft lo hi nu := by
  unfold slotsLeft
  rw [if_neg (not_lt.mpr hle)]
  by_cases hlt : hi < lo + nu
  · rw [if_pos hlt]
    have hq_nn : 0 ≤ (hi - lo) / nu := div_nonneg (by linarith) (le_of_lt hnu)
    have hq_lt : (hi - lo) / nu < 1 := (div_lt_one hnu).mpr (by linarith)
    have hfl : Nat.floor ((hi - lo) / nu) = 0 := Nat.floor_eq_zero.mpr hq_lt
    omega
  · rw [if_neg hlt]
    have hle2 : lo + nu ≤ hi := not_lt.mp hlt
    have hq2_nn : 0 ≤ (hi - (lo + nu)) / nu := div_nonneg (by linarith) (le_of_lt hnu)
    have hq_eq : (hi - lo) / nu = (hi - (lo + nu)) / nu + 1 := by
      field_simp [ne_of_gt hnu]; ring
    rw [hq_eq, Nat.floor_add_one hq2_nn]

theorem slotsLeft_le_real {lo hi nu : ℝ} (hnu : 0 < nu) (hle : lo ≤ hi) :
    (slotsLeft lo hi nu : ℝ) ≤ (hi - lo) / nu + 1 := by
  unfold slotsLeft
  rw [if_neg (not_lt.mpr hle)]
  push_cast
  have h1 : (Nat.floor ((hi - lo) / nu) : ℝ) ≤ (hi - lo) / nu :=
    Nat.floor_le (div_nonneg (by linarith) (le_of_lt hnu))
  linarith

theorem slotsLeft_mono_hi {lo h1 h2 nu : ℝ} (hnu : 0 < nu) (h : h1 ≤ h2) :
    slotsLeft lo h1 nu ≤ slotsLeft lo h2 nu := by
  unfold slotsLeft
  split_ifs with c1 c2 c2
  · exact le_refl 0
  · exact Nat.zero_le _
  · exfalso; linarith
  · have hq : (h1 - lo) / nu ≤ (h2 - lo) / nu := div_le_div_of_nonneg_right (by linarith) (le_of_lt hnu)
    have hfl := Nat.floor_mono hq
    omega

theorem remVisits_pos {lo hi nu : ℝ} (hle : lo ≤ hi) (cl : Bool) :
    1 ≤ remVisits lo hi nu cl := by
  unfold remVisits
  have h1 := slotsLeft_pos (nu := nu) hle
  cases cl <;> simp <;> omega

theorem remVisits_advance {lo hi nu : ℝ} (hnu : 0 < nu) (hle : lo ≤ hi) (cl cl' : Bool) :
    remVisits (lo + nu) hi nu cl' + 1 ≤ remVisits lo hi nu cl := by
  unfold remVisits
  have hstep := slotsLeft_step hnu hle
  have hpos := slotsLeft_pos (nu := nu) hle
  cases cl <;> cases cl' <;> simp <;> omega

theorem remVisits_clip {lo hi nu : ℝ} (hle : lo ≤ hi) :
    remVisits lo hi nu true + 1 = remVisits lo hi nu false := by
  unfold remVisits
  have hpos := slotsLeft_pos (nu := nu) hle
  simp; omega

theorem remVisits_le_real {lo hi nu : ℝ} (hnu : 0 < nu) (hle : lo ≤ hi) (cl : Bool) :
    (remVisits lo hi nu cl : ℝ) ≤ 2 * ((hi - lo) / nu) + 2 := by
  have hnat : remVisits lo hi nu cl ≤ 2 * slotsLeft lo hi nu := by
    unfold remVisits; omega
  have h1 : (remVisits lo hi nu cl : ℝ) ≤ 2 * (slotsLeft lo hi nu : ℝ) := by exact_mod_cast hnat
  have h2 := slotsLeft_le_real hnu hle
  linarith

theorem remVisits_mono_hi {lo h1 h2 nu : ℝ} (hnu : 0 < nu) (h : h1 ≤ h2) (cl : Bool) :
    remVisits lo h1 nu cl ≤ remVisits lo h2 nu cl := by
  unfold remVisits
  have hm := slotsLeft_mono_hi (lo := lo) hnu h
  cases cl <;> simp <;> omega

theorem slotsFuel_ge {lo hi nu : ℝ} (hle : lo ≤ hi) :
    slotsLeft lo hi nu + 1 ≤ slotsFuel lo hi nu := by
  unfold slotsLeft slotsFuel
  simp only [not_lt.mpr hle, ↓reduceIte]
  omega

/-- External cell environment: `cell = none` in ordinary evaluation (Lemma 4.7),
`cell = some (cellLo, cellHi)` with `∀ internal C, nu C ≤ cellHi - cellLo` in clipped evaluation (Lemma 7.7). -/
structure ClipEnv {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) where
  cell : Option (ℝ × ℝ)
  nu_le_cell : ∀ lo hi, cell = some (lo, hi) → ∀ C, ONH.isInternal C = true → ONH.nu C ≤ hi - lo

/-- Window validity for `visitNode` on `(v, cap, parentB)`: `v` can ONLY clip a non-retiring slot
if `v` is the external cell right endpoint `cellHi`, and `v ≤ cellHi` whenever in a clipped cell. -/
def ValidWindow {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} (env : ClipEnv ONH)
    (v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ) : Prop :=
  (cap < (v : WithTop ℝ) ∨ parentB = some v ∨ ∃ lo, env.cell = some (lo, v)) ∧
  (∀ lo hi, env.cell = some (lo, hi) → v ≤ hi) ∧
  (∀ b, parentB = some b → v ≤ b)

/-- Alignment of a live node `X`'s slot `(slotLo, expiry)` with its parent's current nominal right endpoint `parentB`. -/
def ParentAlign {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K)
    (slotLo expiry : ℝ) (parentB : Option ℝ) : Prop :=
  match parentB with
  | none => True
  | some bP =>
    expiry - ONH.S X < bP ∧
    (expiry < bP ∨ ∃ m : ℤ, bP - slotLo = (m : ℝ) * ONH.nu X)

theorem parentAlign_step_self {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {X : Fin ONH.K} {slotLo expiry : ℝ} {parentB : Option ℝ}
    (h : ParentAlign ONH X slotLo expiry parentB) :
    ParentAlign ONH X (slotLo + ONH.nu X) expiry parentB := by
  cases parentB with
  | none => trivial
  | some bP =>
    refine ⟨h.1, ?_⟩
    rcases h.2 with hlt | ⟨m, hm⟩
    · exact Or.inl hlt
    · right; refine ⟨m - 1, ?_⟩
      push_cast; linarith

theorem parentAlign_step_parent {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {X P : Fin ONH.K}
    (hXI : ONH.isInternal X = true) (hp : ONH.forest.parent X = some P)
    {slotLo expiry bP : ℝ} (h : ParentAlign ONH X slotLo expiry (some bP)) :
    ParentAlign ONH X slotLo expiry (some (bP + ONH.nu P)) := by
  have hPI : ONH.isInternal P = true := isInternal_of_parent ONH hp
  have hnuP : 0 < ONH.nu P := ONH.nu_pos P hPI
  refine ⟨by linarith [h.1], ?_⟩
  rcases h.2 with hlt | ⟨m, hm⟩
  · exact Or.inl (by linarith)
  · rcases ONH.dyadic_or_small_mass X P hXI hp with ⟨j, hj⟩ | hsmall
    · right
      refine ⟨m + (2 ^ j : ℕ), ?_⟩
      push_cast
      rw [hj]
      linarith
    · left
      have hS_nn : 0 ≤ ONH.S X := ONH.S_nonneg X
      linarith [h.1]

theorem parentAlign_no_clip {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {X : Fin ONH.K} (hXI : ONH.isInternal X = true)
    {slotLo expiry bP : ℝ} (h : ParentAlign ONH X slotLo expiry (some bP))
    (h1 : slotLo < bP) (h2 : bP < slotLo + ONH.nu X) :
    expiry < bP := by
  rcases h.2 with hlt | ⟨m, hm⟩
  · exact hlt
  · exfalso
    have hnu : 0 < ONH.nu X := ONH.nu_pos X hXI
    have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
    have hm_lt : (m : ℝ) < 1 := by nlinarith
    have hm_int1 : (0 : ℤ) < m := by exact_mod_cast hm_pos
    have hm_int2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
    omega

theorem validWindow_no_double_clip {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {env : ClipEnv ONH}
    {X : Fin ONH.K} (hXI : ONH.isInternal X = true)
    {v : ℝ} {cap : WithTop ℝ} {parentB : Option ℝ} {slotLo expiry : ℝ}
    (hw : ValidWindow env v cap parentB)
    (ha : ParentAlign ONH X slotLo expiry parentB)
    (h1 : slotLo < v) (h2 : v < slotLo + ONH.nu X)
    (hcap : (v : WithTop ℝ) ≤ min cap (expiry : WithTop ℝ)) :
    ∃ lo, env.cell = some (lo, v) := by
  rcases hw.1 with hlt | rfl | hex
  · exfalso
    have hle : (v : WithTop ℝ) ≤ cap := hcap.trans (min_le_left _ _)
    exact not_lt_of_ge hle hlt
  · exfalso
    have hexp_lt : expiry < v := parentAlign_no_clip hXI ha h1 h2
    have hle : (v : WithTop ℝ) ≤ (expiry : WithTop ℝ) := hcap.trans (min_le_right _ _)
    exact not_lt_of_ge (WithTop.coe_le_coe.mp hle) hexp_lt
  · exact hex

/-- Ghost bookkeeping state for amortized potential analysis (never affects runtime execution). -/
structure GhostState {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) where
  clipPt : Fin ONH.K → Option ℝ
  regd : Fin ONH.K → Bool
  unregBound : Fin ONH.K → ℕ → ℕ → ℝ

/-- Registration budget for a non-root node `u` (released once when `splitRunAt` isolates `u` from its run). -/
noncomputable def regBudget {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (u : Fin ONH.K) : ℝ :=
  match ONH.forest.parent u with
  | none => 0
  | some P =>
    let t := (ONH.childOrder P).idxOf u
    let gL := if 0 < t then ONH.gap P (t - 1) else 0
    let gR := if t + 1 < (ONH.childOrder P).length then ONH.gap P t else 0
    evalC0 * (14 + 6 * (ONH.S u / ONH.nu P) + 2 * (gL / ONH.nu P) + 2 * (gR / ONH.nu P))

/-- Opening budget for an internal node `u` (released once when `u` transitions `.unopened → .live`). -/
noncomputable def openBudget {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (u : Fin ONH.K) : ℝ :=
  if ONH.isInternal u then evalC0 * (9 + 3 * (ONH.S u / ONH.nu u)) else 0

theorem regBudget_nonneg {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (u : Fin ONH.K) : 0 ≤ regBudget ONH u := by
  unfold regBudget
  cases hp : ONH.forest.parent u with
  | none => exact le_refl 0
  | some P =>
    have hPI := isInternal_of_parent ONH hp
    have hnuP := le_of_lt (ONH.nu_pos P hPI)
    have hS := ONH.S_nonneg u
    have h1 : 0 ≤ ONH.S u / ONH.nu P := div_nonneg hS hnuP
    have h2 : 0 ≤ (if 0 < (ONH.childOrder P).idxOf u then ONH.gap P ((ONH.childOrder P).idxOf u - 1) else 0) / ONH.nu P := by
      split_ifs
      · exact div_nonneg (ONH.gap_nonneg P _) hnuP
      · exact div_nonneg (le_refl 0) hnuP
    have h3 : 0 ≤ (if (ONH.childOrder P).idxOf u + 1 < (ONH.childOrder P).length then ONH.gap P ((ONH.childOrder P).idxOf u) else 0) / ONH.nu P := by
      split_ifs
      · exact div_nonneg (ONH.gap_nonneg P _) hnuP
      · exact div_nonneg (le_refl 0) hnuP
    exact mul_nonneg evalC0_pos.le (by linarith)

theorem openBudget_nonneg {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (u : Fin ONH.K) : 0 ≤ openBudget ONH u := by
  unfold openBudget
  split_ifs with hI
  · have hnu := le_of_lt (ONH.nu_pos u hI)
    have h1 : 0 ≤ ONH.S u / ONH.nu u := div_nonneg (ONH.S_nonneg u) hnu
    exact mul_nonneg evalC0_pos.le (by linarith)
  · exact le_refl 0

/-- Potential of a piece `p` in `X`'s list BEFORE visiting `p` in the current slot `[slotLo, slotLo + nu X)`. -/
noncomputable def piecePotBefore {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (ghost : GhostState ONH)
    (X : Fin ONH.K) (slotLo : ℝ) (cl : Bool) : EvalPiece ONH.K → ℝ
  | .reg c =>
    match st.status c with
    | .live _ exp_c _ => evalC0 * (remVisits slotLo exp_c (ONH.nu X) cl : ℝ)
    | .unopened => evalC0 * (5 + 2 * (ONH.S c / ONH.nu X))
    | .retired => evalC0
  | .unreg lo hi =>
    evalC0 * (remVisits slotLo (ghost.unregBound X lo hi) (ONH.nu X) cl : ℝ)

/-- Potential of a piece `p` in `X`'s `doneRev` AFTER visiting `p` in the current slot `[slotLo, slotLo + nu X)`. -/
noncomputable def piecePotAfter {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (ghost : GhostState ONH)
    (X : Fin ONH.K) (slotLo : ℝ) (cl : Bool) : EvalPiece ONH.K → ℝ
  | .reg c =>
    match st.status c with
    | .live _ exp_c _ => evalC0 * ((remVisits slotLo exp_c (ONH.nu X) cl - 1 : ℕ) : ℝ)
    | .unopened => 0
    | .retired => 0
  | .unreg lo hi =>
    evalC0 * ((remVisits slotLo (ghost.unregBound X lo hi) (ONH.nu X) cl - 1 : ℕ) : ℝ)

theorem piecePotBefore_nonneg {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (ghost : GhostState ONH)
    {X : Fin ONH.K} (hXI : ONH.isInternal X = true) (slotLo : ℝ) (cl : Bool) (p : EvalPiece ONH.K) :
    0 ≤ piecePotBefore ONH st ghost X slotLo cl p := by
  have hC0 : (0 : ℝ) ≤ evalC0 := by have := evalC0_ge; linarith
  cases p with
  | reg c =>
    unfold piecePotBefore
    dsimp only
    cases st.status c with
    | live _ _ _ => exact mul_nonneg hC0 (Nat.cast_nonneg _)
    | unopened =>
      have h1 : 0 ≤ ONH.S c / ONH.nu X := div_nonneg (ONH.S_nonneg c) (le_of_lt (ONH.nu_pos X hXI))
      nlinarith
    | retired => exact hC0
  | unreg lo hi =>
    unfold piecePotBefore
    exact mul_nonneg hC0 (Nat.cast_nonneg _)

theorem piecePotAfter_nonneg {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (ghost : GhostState ONH)
    (X : Fin ONH.K) (slotLo : ℝ) (cl : Bool) (p : EvalPiece ONH.K) :
    0 ≤ piecePotAfter ONH st ghost X slotLo cl p := by
  have hC0 : (0 : ℝ) ≤ evalC0 := by have := evalC0_ge; linarith
  cases p with
  | reg c =>
    unfold piecePotAfter
    dsimp only
    cases st.status c with
    | live _ _ _ => exact mul_nonneg hC0 (Nat.cast_nonneg _)
    | unopened => exact le_refl 0
    | retired => exact le_refl 0
  | unreg lo hi =>
    unfold piecePotAfter
    exact mul_nonneg hC0 (Nat.cast_nonneg _)

/-- Local live potential of a single node `X` (checked out onto the recursion stack while `onStack X`). -/
noncomputable def liveNodePot {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (ghost : GhostState ONH) (X : Fin ONH.K) : ℝ :=
  match st.status X with
  | .live slotLo expiry pieces =>
    evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) +
      (pieces.map (piecePotBefore ONH st ghost X slotLo (ghost.clipPt X).isSome)).sum
  | _ => 0

theorem liveNodePot_nonneg {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    {cuts : Finset ℕ} {st : EvalState ONH hN} {ghost : GhostState ONH} {onStack : Fin ONH.K → Prop}
    (hinv : StructInv ONH cuts st onStack) (X : Fin ONH.K) (hnot : ¬ onStack X) :
    0 ≤ liveNodePot ONH st ghost X := by
  unfold liveNodePot
  cases hs : st.status X with
  | unopened => exact le_refl 0
  | retired => exact le_refl 0
  | live sl ex ps =>
    have hXI := (hinv.live_valid X sl ex ps hnot hs).1
    have h1 : 0 ≤ evalC0 * (remVisits sl ex (ONH.nu X) (ghost.clipPt X).isSome : ℝ) :=
      mul_nonneg (by have := evalC0_ge; linarith) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (ps.map (piecePotBefore ONH st ghost X sl (ghost.clipPt X).isSome)).sum :=
      List.sum_nonneg (fun r hr => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
        exact piecePotBefore_nonneg ONH st ghost hXI sl (ghost.clipPt X).isSome p)
    linarith

/-- Total amortized potential `Φ(st, ghost)` for all nodes not currently checked out on `onStack`. -/
noncomputable def evalPot {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (ghost : GhostState ONH) (onStack : Fin ONH.K → Prop)
    [DecidablePred onStack] : ℝ :=
  (splitFindminSFM.remCost st.sfm : ℝ)
  + ∑ x : Fin D.N, (if st.emitted x = ⊤ then evalC0 * (1 + ((D.outAdj x).length : ℝ)) else 0)
  + ∑ u : Fin ONH.K, (if ghost.regd u = false then regBudget ONH u else 0)
  + ∑ u : Fin ONH.K, (match st.status u with | .unopened => openBudget ONH u | _ => 0)
  + ∑ u : Fin ONH.K, (if onStack u then 0 else liveNodePot ONH st ghost u)

theorem evalPot_nonneg {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    {cuts : Finset ℕ} {st : EvalState ONH hN} {ghost : GhostState ONH} {onStack : Fin ONH.K → Prop}
    [DecidablePred onStack] (hinv : StructInv ONH cuts st onStack) :
    0 ≤ evalPot ONH st ghost onStack := by
  unfold evalPot
  have hC0 : (0 : ℝ) ≤ evalC0 := by have := evalC0_ge; linarith
  have h1 : (0 : ℝ) ≤ (splitFindminSFM.remCost st.sfm : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ x : Fin D.N, (if st.emitted x = ⊤ then evalC0 * (1 + ((D.outAdj x).length : ℝ)) else 0) :=
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact mul_nonneg hC0 (by positivity)
      · exact le_refl 0
  have h3 : 0 ≤ ∑ u : Fin ONH.K, (if ghost.regd u = false then regBudget ONH u else 0) :=
    Finset.sum_nonneg fun u _ => by split_ifs; exact regBudget_nonneg ONH u; exact le_refl 0
  have h4 : 0 ≤ ∑ u : Fin ONH.K, (match st.status u with | .unopened => openBudget ONH u | _ => 0) :=
    Finset.sum_nonneg fun u _ => by
      cases st.status u
      · exact openBudget_nonneg ONH u
      · exact le_refl 0
      · exact le_refl 0
  have h5 : 0 ≤ ∑ u : Fin ONH.K, (if onStack u then 0 else liveNodePot ONH st ghost u) :=
    Finset.sum_nonneg fun u _ => by
      split_ifs with hst
      · exact le_refl 0
      · exact liveNodePot_nonneg ONH hinv u hst
  linarith

/-- Ghost invariant on a single live piece list `pieces` of internal node `X` at slot `slotLo`. -/
def PiecesGhostValid {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (X : Fin ONH.K) (slotLo : ℝ) (st : EvalState ONH hN) (ghost : GhostState ONH)
    (pieces : List (EvalPiece ONH.K)) : Prop :=
  (∀ c, .reg c ∈ pieces →
    ∃ sl_c exp_c ps_c, st.status c = .live sl_c exp_c ps_c ∧ slotLo ≤ exp_c) ∧
  (∀ lo hi, .unreg lo hi ∈ pieces →
    (∀ (t : ℕ) (ht : t < (ONH.childOrder X).length), lo ≤ t → t ≤ hi →
      ghost.regd ((ONH.childOrder X)[t]'ht) = false) ∧
    slotLo ≤ ghost.unregBound X lo hi ∧
    ∃ x : Fin D.N, runLeafLo ONH X lo ≤ (ONH.leafPos x).val ∧
      (ONH.leafPos x).val < runLeafHi ONH X hi ∧
      st.tent x ≤ (ghost.unregBound X lo hi : WithTop ℝ))

/-- Full live + ghost invariant across all off-stack nodes (independent of `ClipEnv`!). -/
structure GhostInv {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (ghost : GhostState ONH)
    (onStack : Fin ONH.K → Prop) : Prop where
  unop_not_regd : ∀ u w : Fin ONH.K, st.status u = .unopened →
    ONH.forest.parent w = some u → ghost.regd w = false
  live_ghost : ∀ (X : Fin ONH.K) (slotLo expiry : ℝ) (pieces : List (EvalPiece ONH.K)),
    ¬ onStack X →
    st.status X = .live slotLo expiry pieces →
    slotLo ≤ expiry ∧
    (ghost.clipPt X).getD slotLo ≤ expiry ∧
    PiecesGhostValid ONH X slotLo st ghost pieces ∧
    (∀ cPt, ghost.clipPt X = some cPt → slotLo < cPt ∧ cPt < slotLo + ONH.nu X) ∧
    (∀ c, .reg c ∈ pieces → ∀ slc exc psc, st.status c = .live slc exc psc →
      (ghost.clipPt c).getD slc = (ghost.clipPt X).getD slotLo) ∧
    (∀ P slP expP psP, ¬ onStack P → ONH.forest.parent X = some P → st.status P = .live slP expP psP →
      ParentAlign ONH X slotLo expiry (some (slP + ONH.nu P)))

/-- Helper: bound the initial potential `evalPot ONH st0 ghost0 (fun _ => False)` by
`O(D.M + ONH.c0 * D.N * tau D.N)` using `ONH.sum_S_div_nu_le` and `ONH.sum_gaps_div_nu_le`! -/
theorem initPot_le {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st0 : EvalState ONH hN) (hst : st0.status = fun _ => .unopened) :
    let ghost0 : GhostState ONH := { clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0 }
    evalPot ONH st0 ghost0 (fun _ => False) ≤
      (splitFindminSFM.remCost st0.sfm : ℝ) +
      evalC0 * (D.M : ℝ) + (420 * evalC0 * ONH.c0) * (D.N : ℝ) := by
  intro ghost0
  have hc0 : 1 ≤ ONH.c0 := ONH.c0_ge_one
  have hK : (ONH.K : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast ONH.K_le
  have hN_nn : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg D.N
  have hC0_pos : (0 : ℝ) < evalC0 := by have := evalC0_ge; linarith
  -- 1. Emission term: `∑ x, evalC0 * (1 + outAdj.length) = evalC0 * (N + M)`!
  have hterm_emit :
      ∑ x : Fin D.N, (if st0.emitted x = ⊤ then evalC0 * (1 + ((D.outAdj x).length : ℝ)) else 0) ≤
        evalC0 * ((D.N : ℝ) + (D.M : ℝ)) := by
    have hle1 : ∑ x : Fin D.N, (if st0.emitted x = ⊤ then evalC0 * (1 + ((D.outAdj x).length : ℝ)) else 0) ≤
        ∑ x : Fin D.N, evalC0 * (1 + ((D.outAdj x).length : ℝ)) :=
      Finset.sum_le_sum fun x _ => by
        split_ifs
        · exact le_refl _
        · exact mul_nonneg (le_of_lt hC0_pos) (by positivity)
    have hsum_deg : (∑ x : Fin D.N, (D.outAdj x).length : ℕ) = D.M := by
      have hcard : ∀ x : Fin D.N, (D.outAdj x).length = (Finset.univ.filter fun e : Fin D.M => D.src e = x).card := by
        intro x
        rw [← List.toFinset_card_of_nodup (D.outAdj_nodup x)]
        congr 1; ext e; simp [D.outAdj_mem]
      simp_rw [hcard]
      rw [← Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun e h1 h2 =>
        hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      have huniv : Finset.univ.biUnion (fun x : Fin D.N => Finset.univ.filter fun e : Fin D.M => D.src e = x) = Finset.univ := by
        ext e; simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hsum_eq : ∑ x : Fin D.N, evalC0 * (1 + ((D.outAdj x).length : ℝ)) =
        evalC0 * ((D.N : ℝ) + (D.M : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hcast : ∑ x : Fin D.N, ((D.outAdj x).length : ℝ) = (D.M : ℝ) := by
        exact_mod_cast hsum_deg
      rw [hcast]
    linarith
  -- 2. Open budget term: `∑ u internal, evalC0 * (9 + 3 * S u / nu u) ≤ evalC0 * (18 * N + 24 * c0 * N)`!
  have hterm_open :
      ∑ u : Fin ONH.K, (match st0.status u with | .unopened => openBudget ONH u | _ => 0) ≤
        evalC0 * (18 * (D.N : ℝ) + 24 * ONH.c0 * (D.N : ℝ)) := by
    have hle1 : ∑ u : Fin ONH.K, (match st0.status u with | .unopened => openBudget ONH u | _ => 0) ≤
        ∑ u ∈ Finset.univ.filter (fun u : Fin ONH.K => ONH.isInternal u = true),
          evalC0 * (9 + 3 * (ONH.S u / ONH.nu u)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [hst]; dsimp only; unfold openBudget
      split_ifs <;> linarith
    have hsum_S := ONH.sum_S_div_nu_le
    have hcard_le : ((Finset.univ.filter (fun u : Fin ONH.K => ONH.isInternal u = true)).card : ℝ) ≤ (ONH.K : ℝ) := by
      exact_mod_cast (Finset.card_filter_le Finset.univ (fun u : Fin ONH.K => ONH.isInternal u = true)).trans (by simp)
    have hexp : ∑ u ∈ Finset.univ.filter (fun u : Fin ONH.K => ONH.isInternal u = true),
        evalC0 * (9 + 3 * (ONH.S u / ONH.nu u)) =
        evalC0 * (9 * ((Finset.univ.filter (fun u : Fin ONH.K => ONH.isInternal u = true)).card : ℝ) +
          3 * ∑ u ∈ Finset.univ.filter (fun u : Fin ONH.K => ONH.isInternal u = true), ONH.S u / ONH.nu u) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ 9,
        ← Finset.mul_sum]
    rw [hexp] at hle1
    nlinarith [hC0_pos, hK, hsum_S, hcard_le]
  -- 3. Registration budget term: `∑ u, regBudget u ≤ evalC0 * (28 * N + 24 * c0 * N + 112 * c0 * N)`!
  have hterm_reg :
      ∑ u : Fin ONH.K, (if ghost0.regd u = false then regBudget ONH u else 0) ≤
        evalC0 * (28 * (D.N : ℝ) + 136 * ONH.c0 * (D.N : ℝ)) := by
    simp only [ghost0, ↓reduceIte]
    -- Split `regBudget u` into `14`, `6 * S u / nu P`, and `2 * (gL + gR) / nu P`!
    have hS_par : ∑ u : Fin ONH.K, (match ONH.forest.parent u with | none => 0 | some P => ONH.S u / ONH.nu P) ≤
        4 * ONH.c0 * (D.N : ℝ) := by
      have hpt : ∀ u : Fin ONH.K,
          (match ONH.forest.parent u with | none => 0 | some P => ONH.S u / ONH.nu P) ≤
            if ONH.isInternal u = true then (1 / 2 : ℝ) * (ONH.S u / ONH.nu u) else 0 := by
        intro u
        cases hp : ONH.forest.parent u with
        | none =>
          split_ifs with hI
          · exact mul_nonneg (by norm_num) (div_nonneg (ONH.S_nonneg u) (le_of_lt (ONH.nu_pos u hI)))
          · exact le_refl 0
        | some P =>
          by_cases hI : ONH.isInternal u = true
          · simp only [hI, ↓reduceIte]
            have hnuu : 0 < ONH.nu u := ONH.nu_pos u hI
            have h2 := ONH.parent_nu_ge_two_mul u P hI hp
            have hnuP : 0 < ONH.nu P := by linarith
            have hS : 0 ≤ ONH.S u := ONH.S_nonneg u
            rw [div_le_iff₀ hnuP]
            have hdiv : (1 / 2 : ℝ) * (ONH.S u / ONH.nu u) * ONH.nu P =
                ONH.S u * (ONH.nu P / (2 * ONH.nu u)) := by field_simp [ne_of_gt hnuu]
            rw [hdiv]
            have hrat : 1 ≤ ONH.nu P / (2 * ONH.nu u) := (one_le_div (by linarith)).mpr h2
            nlinarith
          · have hbf : ONH.isInternal u = false := by cases h : ONH.isInternal u; rfl; exact absurd h hI
            have hleaf := leaf_rep_eq_of_not_internal ONH hbf
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            rw [← hleaf, ONH.S_leaf, zero_div]
      have h1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpt u
      rw [← Finset.sum_filter, ← Finset.mul_sum] at h1
      linarith [ONH.sum_S_div_nu_le]
    have hgap_par : ∑ u : Fin ONH.K, (match ONH.forest.parent u with
        | none => 0
        | some P =>
          let t := (ONH.childOrder P).idxOf u
          let gL := if 0 < t then ONH.gap P (t - 1) else 0
          let gR := if t + 1 < (ONH.childOrder P).length then ONH.gap P t else 0
          (gL + gR) / ONH.nu P) ≤ 56 * ONH.c0 * (D.N : ℝ) := by
      have hlist_fin : ∀ {α : Type} (l : List α) (f : α → ℝ),
          (l.map f).sum = ∑ i : Fin l.length, f (l[i.val]'i.isLt) := by
        intro α l f
        induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.sum_cons, ih]
          exact (Fin.sum_univ_succ (fun i : Fin (tl.length + 1) => f ((a :: tl)[i.val]'i.isLt))).symm
      let fGap : Fin ONH.K → ℝ := fun u =>
        match ONH.forest.parent u with
        | none => 0
        | some P =>
          let t := (ONH.childOrder P).idxOf u
          let gL := if 0 < t then ONH.gap P (t - 1) else 0
          let gR := if t + 1 < (ONH.childOrder P).length then ONH.gap P t else 0
          (gL + gR) / ONH.nu P
      have hgroup : ∑ u : Fin ONH.K, fGap u =
          ∑ P ∈ Finset.univ.filter (fun P : Fin ONH.K => ONH.isInternal P = true),
            ∑ u ∈ Finset.univ.filter (fun u : Fin ONH.K => ONH.forest.parent u = some P), fGap u := by
        rw [← Finset.sum_biUnion (fun P1 _ P2 _ hne => Finset.disjoint_left.mpr fun u h1 h2 =>
          hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hnot
        cases hp : ONH.forest.parent u with
        | none => simp [fGap, hp]
        | some P =>
          exfalso; apply hnot
          exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isInternal_of_parent ONH hp⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      change ∑ u : Fin ONH.K, fGap u ≤ _
      rw [hgroup]
      have hperP : ∀ P ∈ Finset.univ.filter (fun P : Fin ONH.K => ONH.isInternal P = true),
          ∑ u ∈ Finset.univ.filter (fun u : Fin ONH.K => ONH.forest.parent u = some P), fGap u ≤
            2 * ((∑ j ∈ Finset.range ((ONH.childOrder P).length - 1), ONH.gap P j) / ONH.nu P) := by
        intro P hPm
        have hPI : ONH.isInternal P = true := (Finset.mem_filter.mp hPm).2
        have hnuP : 0 < ONH.nu P := ONH.nu_pos P hPI
        have hset_eq : Finset.univ.filter (fun u : Fin ONH.K => ONH.forest.parent u = some P) =
            (ONH.childOrder P).toFinset := by
          ext u; simp [ONH.childOrder_mem]
        rw [hset_eq, List.sum_toFinset _ (ONH.childOrder_nodup P), hlist_fin]
        have hterm : ∀ i : Fin (ONH.childOrder P).length,
            fGap ((ONH.childOrder P)[i.val]'i.isLt) =
              (if 0 < i.val then ONH.gap P (i.val - 1) / ONH.nu P else 0) +
              (if i.val + 1 < (ONH.childOrder P).length then ONH.gap P i.val / ONH.nu P else 0) := by
          intro i
          have hp : ONH.forest.parent ((ONH.childOrder P)[i.val]'i.isLt) = some P :=
            (ONH.childOrder_mem P _).mp (List.getElem_mem i.isLt)
          have hidx : (ONH.childOrder P).idxOf ((ONH.childOrder P)[i.val]'i.isLt) = i.val := by
            have hlt := List.idxOf_lt_length_iff.mpr (List.getElem_mem i.isLt)
            exact (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup P)).mp (List.getElem_idxOf hlt)
          simp only [fGap, hp, hidx]
          split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        set d := (ONH.childOrder P).length
        have hsumR : ∑ i : Fin d, (if i.val + 1 < d then ONH.gap P i.val / ONH.nu P else 0) =
            ∑ j ∈ Finset.range (d - 1), ONH.gap P j / ONH.nu P := by
          rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 < d then ONH.gap P k / ONH.nu P else 0) d]
          cases hd : d with
          | zero => simp
          | succ m =>
            rw [Nat.succ_sub_one, Finset.sum_range_succ]
            have h1 : ∀ k ∈ Finset.range m,
                (if k + 1 < m + 1 then ONH.gap P k / ONH.nu P else 0) = ONH.gap P k / ONH.nu P := by
              intro k hk; rw [Finset.mem_range] at hk; simp [show k + 1 < m + 1 by omega]
            rw [Finset.sum_congr rfl h1, show (if m + 1 < m + 1 then ONH.gap P m / ONH.nu P else 0) = 0 by simp, add_zero]
        have hsumL : ∑ i : Fin d, (if 0 < i.val then ONH.gap P (i.val - 1) / ONH.nu P else 0) =
            ∑ j ∈ Finset.range (d - 1), ONH.gap P j / ONH.nu P := by
          rw [Fin.sum_univ_eq_sum_range (fun k => if 0 < k then ONH.gap P (k - 1) / ONH.nu P else 0) d]
          cases hd : d with
          | zero => simp
          | succ m =>
            rw [Nat.succ_sub_one, Finset.sum_range_succ']
            simp only [Nat.lt_irrefl, ↓reduceIte, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
        rw [hsumL, hsumR, Finset.sum_div]; linarith
      have hsum_all := Finset.sum_le_sum hperP
      rw [← Finset.mul_sum] at hsum_all
      linarith [ONH.sum_gaps_div_nu_le]
    have hsplit : ∑ u : Fin ONH.K, regBudget ONH u ≤
        evalC0 * (14 * (ONH.K : ℝ) +
          6 * ∑ u : Fin ONH.K, (match ONH.forest.parent u with | none => 0 | some P => ONH.S u / ONH.nu P) +
          2 * ∑ u : Fin ONH.K, (match ONH.forest.parent u with
            | none => 0
            | some P =>
              let t := (ONH.childOrder P).idxOf u
              let gL := if 0 < t then ONH.gap P (t - 1) else 0
              let gR := if t + 1 < (ONH.childOrder P).length then ONH.gap P t else 0
              (gL + gR) / ONH.nu P)) := by
      have hpt : ∀ u : Fin ONH.K,
          regBudget ONH u ≤ evalC0 * (14 +
            6 * (match ONH.forest.parent u with | none => 0 | some P => ONH.S u / ONH.nu P) +
            2 * (match ONH.forest.parent u with
              | none => 0
              | some P =>
                let t := (ONH.childOrder P).idxOf u
                let gL := if 0 < t then ONH.gap P (t - 1) else 0
                let gR := if t + 1 < (ONH.childOrder P).length then ONH.gap P t else 0
                (gL + gR) / ONH.nu P)) := by
        intro u; unfold regBudget
        cases ONH.forest.parent u with
        | none => have := evalC0_pos; simp only [mul_zero,add_zero]; linarith
        | some P => dsimp only; ring_nf; exact le_refl _
      have h1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpt u
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm _ 14,
        ← Finset.mul_sum, ← Finset.mul_sum] at h1
      exact h1
    nlinarith [hC0_pos, hK, hS_par, hgap_par, hsplit]
  -- 4. Live node term is `0` since `st0.status = fun _ => .unopened`!
  have hterm_live : ∑ u : Fin ONH.K, (if False then 0 else liveNodePot ONH st0 ghost0 u) = 0 := by
    apply Finset.sum_eq_zero; intro u _; simp [liveNodePot, hst]
  unfold evalPot
  rw [hterm_live, add_zero]
  have hDN_le : (D.N : ℝ) ≤ ONH.c0 * (D.N : ℝ) := by nlinarith [hc0, hN_nn]
  have hC0_le : evalC0 * (D.N : ℝ) ≤ evalC0 * ONH.c0 * (D.N : ℝ) := by nlinarith [hC0_pos, hDN_le]
  have hpos_term : 0 ≤ evalC0 * ONH.c0 * (D.N : ℝ) := by nlinarith [hC0_pos, hc0, hN_nn]
  have hcomb : evalC0 * ((D.N : ℝ) + (D.M : ℝ)) +
      evalC0 * (28 * (D.N : ℝ) + 136 * ONH.c0 * (D.N : ℝ)) +
      evalC0 * (18 * (D.N : ℝ) + 24 * ONH.c0 * (D.N : ℝ)) =
      evalC0 * (D.M : ℝ) + 47 * (evalC0 * (D.N : ℝ)) + 160 * (evalC0 * ONH.c0 * (D.N : ℝ)) := by ring
  have h420 : 420 * evalC0 * ONH.c0 * (D.N : ℝ) = 420 * (evalC0 * ONH.c0 * (D.N : ℝ)) := by ring
  linarith [hterm_emit, hterm_open, hterm_reg, hC0_le, hpos_term, hcomb, h420]

/-- Helper: `decreaseLeaf` preserves `GhostInv` and does not increase `evalPot`! -/
theorem decreaseLeaf_ghost_pot {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {cuts : Finset ℕ} {st : EvalState ONH hN} {ghost : GhostState ONH}
    {onStack : Fin ONH.K → Prop} [DecidablePred onStack]
    (hinv : StructInv ONH cuts st onStack) (hg : GhostInv ONH st ghost onStack)
    (y : Fin D.N) (val : WithTop ℝ) :
    let st' := (decreaseLeaf y val st).val
    GhostInv ONH st' ghost onStack ∧
    evalPot ONH st' ghost onStack ≤ evalPot ONH st ghost onStack := by
  have hd := decreaseLeaf_spec hinv y val
  set st' := (decreaseLeaf y val st).val
  have hpg : ∀ X sl ps, PiecesGhostValid ONH X sl st ghost ps → PiecesGhostValid ONH X sl st' ghost ps := by
    intro X sl ps hp
    refine ⟨fun c hc => by rw [hd.2.2.1]; exact hp.1 c hc, fun lo hi hm => ?_⟩
    obtain ⟨h1, h2, x, hx1, hx2, hx3⟩ := hp.2 lo hi hm
    exact ⟨h1, h2, x, hx1, hx2, (hd.2.2.2.2.2.2.1 x).trans hx3⟩
  refine ⟨?_, ?_⟩
  · exact
      { unop_not_regd := fun u w hu => hg.unop_not_regd u w (by rwa [hd.2.2.1] at hu)
        live_ghost := fun X sl ex ps hnot hs => by
          rw [hd.2.2.1] at hs
          obtain ⟨h1, h1b, h2, h3, h3b, h4⟩ := hg.live_ghost X sl ex ps hnot hs
          exact ⟨h1, h1b, hpg X sl ps h2, h3, fun c hc slc exc psc hsc => h3b c hc slc exc psc (by rwa [hd.2.2.1] at hsc),
            fun P slP expP psP hnotP hp hP => h4 P slP expP psP hnotP hp (by rwa [hd.2.2.1] at hP)⟩ }
  · unfold evalPot
    have h1 : (splitFindminSFM.remCost st'.sfm : ℝ) ≤ (splitFindminSFM.remCost st.sfm : ℝ) := by
      exact_mod_cast hd.2.2.2.2.2.2.2.2
    have hlive : ∀ u, liveNodePot ONH st' ghost u = liveNodePot ONH st ghost u := by
      intro u; unfold liveNodePot
      rw [hd.2.2.1]
      cases st.status u with
      | unopened => rfl
      | retired => rfl
      | live sl ex ps =>
        dsimp only; congr 2; apply List.map_congr_left; intro p _
        cases p with
        | reg c => simp [piecePotBefore, hd.2.2.1]
        | unreg lo hi => rfl
    simp_rw [hd.2.1, hd.2.2.1, hlive]
    linarith

/-- Helper: `relaxOutAdj` preserves `GhostInv` and does not increase `evalPot`! -/
theorem relaxOutAdj_ghost_pot {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (d : ℝ) :
    ∀ (es : List (Fin D.M)) (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
      (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
      StructInv ONH cuts st onStack → GhostInv ONH st ghost onStack →
      let st' := (relaxOutAdj d es st).val
      GhostInv ONH st' ghost onStack ∧
      evalPot ONH st' ghost onStack ≤ evalPot ONH st ghost onStack := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ hg; exact ⟨hg, le_refl _⟩
  | cons e rest ih =>
    intro cuts st ghost onStack _ hinv hg
    have hd := decreaseLeaf_spec hinv (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ)
    have hdg := decreaseLeaf_ghost_pot hinv hg (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ)
    have hrec := ih cuts _ ghost onStack hd.1 hdg.1
    simp only [relaxOutAdj, Comp.bind_val', Comp.realAdd_val]
    exact ⟨hrec.1, hrec.2.trans hdg.2⟩

/-- Helper: `postExtOffers` preserves `GhostInv` and does not increase `evalPot`! -/
theorem postExtOffers_ghost_pot {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} :
    ∀ (offers : List (Fin D.N × ℝ)) (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
      (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
      StructInv ONH cuts st onStack → GhostInv ONH st ghost onStack →
      let st' := (postExtOffers offers st).val
      GhostInv ONH st' ghost onStack ∧
      evalPot ONH st' ghost onStack ≤ evalPot ONH st ghost onStack := by
  intro offers
  induction offers with
  | nil => intro _ _ _ _ _ _ hg; exact ⟨hg, le_refl _⟩
  | cons hd tl ih =>
    intro cuts st ghost onStack _ hinv hg
    obtain ⟨x, v⟩ := hd
    have h1 := decreaseLeaf_spec hinv x (v : WithTop ℝ)
    have h1g := decreaseLeaf_ghost_pot hinv hg x (v : WithTop ℝ)
    have hrec := ih cuts _ ghost onStack h1.1 h1g.1
    simp only [postExtOffers, Comp.bind_val']
    exact ⟨hrec.1, hrec.2.trans h1g.2⟩

/-- Helper: checking a node `X` out of `onStack` (`onStack' := fun u => onStack u ∨ u = X`)
splits `evalPot ... onStack = evalPot ... onStack' + liveNodePot ... X`! -/
theorem evalPot_checkout {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (ghost : GhostState ONH)
    (onStack : Fin ONH.K → Prop) [DecidablePred onStack]
    (X : Fin ONH.K) (hnot : ¬ onStack X) :
    evalPot ONH st ghost onStack =
      evalPot ONH st ghost (fun u => onStack u ∨ u = X) + liveNodePot ONH st ghost X := by
  unfold evalPot
  have hsum : ∑ u : Fin ONH.K, (if onStack u then 0 else liveNodePot ONH st ghost u) =
      (∑ u : Fin ONH.K, (if onStack u ∨ u = X then 0 else liveNodePot ONH st ghost u)) +
        liveNodePot ONH st ghost X := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ X)]
    simp only [hnot, ↓reduceIte]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ X)]
    have hX0 : (if onStack X ∨ X = X then 0 else liveNodePot ONH st ghost X) = 0 := by simp
    rw [hX0, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hne : u ≠ X := (Finset.mem_erase.mp hu).1
    simp [hne]
  linarith

/-- Zipper termination measure: drops strictly on every `scanZipper` step (`≥ 1` on `.reg` or unsplit `.unreg`,
`3` on a `.unreg` split). -/
def zipperMeasure {K : ℕ} : List (EvalPiece K) → ℕ
  | [] => 0
  | .reg _ :: rest => 1 + zipperMeasure rest
  | .unreg lo hi :: rest => 4 * (hi - lo + 1) + zipperMeasure rest

theorem zipperMeasure_append {K : ℕ} (l1 l2 : List (EvalPiece K)) :
    zipperMeasure (l1 ++ l2) = zipperMeasure l1 + zipperMeasure l2 := by
  induction l1 with
  | nil => simp [zipperMeasure]
  | cons p rest ih =>
    cases p with
    | reg c => simp [zipperMeasure, ih]; omega
    | unreg lo hi => simp [zipperMeasure, ih]; omega

theorem zipperMeasure_le_four_mul {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K) :
    ∀ (ps : List (EvalPiece ONH.K)) (start : ℕ),
      (∀ p ∈ ps, match p with
        | .reg c => ONH.forest.parent c = some X
        | .unreg lo hi => lo ≤ hi ∧ hi < (ONH.childOrder X).length) →
      ps.Pairwise (fun p1 p2 => pieceHiIdx ONH X p1 < pieceLoIdx ONH X p2) →
      (∀ p ∈ ps, start ≤ pieceLoIdx ONH X p) →
      zipperMeasure ps ≤ 4 * ((ONH.childOrder X).length - start) := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _; simp [zipperMeasure]
  | cons p rest ih =>
    intro start hwf hord hge
    obtain ⟨hpair_hd, hord_rest⟩ := List.pairwise_cons.mp hord
    have hwf_hd := hwf p (List.mem_cons_self ..)
    have hwf_rest : ∀ q ∈ rest, match q with
        | .reg c => ONH.forest.parent c = some X
        | .unreg lo hi => lo ≤ hi ∧ hi < (ONH.childOrder X).length :=
      fun q hq => hwf q (List.mem_cons_of_mem _ hq)
    have hge_hd := hge p (List.mem_cons_self ..)
    have hrec := ih (pieceHiIdx ONH X p + 1) hwf_rest hord_rest (fun q hq => hpair_hd q hq)
    cases p with
    | reg c =>
      have hidx_lt : (ONH.childOrder X).idxOf c < (ONH.childOrder X).length :=
        List.idxOf_lt_length_iff.mpr ((ONH.childOrder_mem X c).mpr hwf_hd)
      simp only [pieceLoIdx, pieceHiIdx] at hge_hd hrec
      simp only [zipperMeasure]; omega
    | unreg lo hi =>
      simp only [pieceLoIdx, pieceHiIdx] at hge_hd hrec
      simp only [zipperMeasure]; omega

/-- Locality & arc-lower-bound property for tentative decreases outside subtree `X`. -/
def ExtDecrease {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (X : Fin ONH.K) (u : ℝ) (st st' : EvalState ONH hN) : Prop :=
  ∀ z : Fin D.N, ¬ ONH.forest.IsAncestor X (ONH.leaf z) →
    st'.tent z = st.tent z ∨
    ∃ (y : Fin D.N) (e : Fin D.M),
      ONH.forest.IsAncestor X (ONH.leaf y) ∧ e ∈ D.outAdj y ∧ D.dst e = z ∧
      ((u + D.len e : ℝ) : WithTop ℝ) ≤ st'.tent z

theorem extDecrease_refl {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (X : Fin ONH.K) (u : ℝ) (st : EvalState ONH hN) :
    ExtDecrease ONH X u st st :=
  fun _ _ => Or.inl rfl

theorem extDecrease_trans {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {X : Fin ONH.K} {u1 u2 : ℝ} {st st1 st2 : EvalState ONH hN}
    (h1 : ExtDecrease ONH X u1 st st1) (h2 : ExtDecrease ONH X u2 st1 st2) (hle : u1 ≤ u2) :
    ExtDecrease ONH X u1 st st2 := by
  intro z hz
  rcases h2 z hz with heq | ⟨y, e, hanc, he, hdst, hle2⟩
  · rw [heq]; exact h1 z hz
  · right
    refine ⟨y, e, hanc, he, hdst, (WithTop.coe_le_coe.mpr (by linarith)).trans hle2⟩

theorem extDecrease_of_anc {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {X c : Fin ONH.K} (hanc : ONH.forest.IsAncestor X c) {u u' : ℝ} (hle : u ≤ u')
    {st st' : EvalState ONH hN} (h : ExtDecrease ONH c u' st st') :
    ExtDecrease ONH X u st st' := by
  intro z hz
  have hzc : ¬ ONH.forest.IsAncestor c (ONH.leaf z) := fun hc => hz (ONH.forest.isAncestor_trans hanc hc)
  rcases h z hzc with heq | ⟨y, e, hy, he, hdst, hle'⟩
  · exact Or.inl heq
  · right
    exact ⟨y, e, ONH.forest.isAncestor_trans hanc hy, he, hdst,
      (WithTop.coe_le_coe.mpr (by linarith)).trans hle'⟩

theorem relaxOutAdj_extDecrease {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {X : Fin ONH.K} {y : Fin D.N} (hy : ONH.forest.IsAncestor X (ONH.leaf y))
    {u d : ℝ} (hud : u ≤ d) :
    ∀ (es : List (Fin D.M)) (cuts : Finset ℕ) (st : EvalState ONH hN) (onStack : Fin ONH.K → Prop),
      StructInv ONH cuts st onStack →
      (∀ e ∈ es, e ∈ D.outAdj y) →
      ExtDecrease ONH X u st (relaxOutAdj d es st).val := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _; exact extDecrease_refl ONH X u _
  | cons e rest ih =>
    intro cuts st onStack hinv hes
    have hd := decreaseLeaf_spec hinv (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ)
    set st1 := (decreaseLeaf (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ) st).val
    have hrec := ih cuts st1 onStack hd.1 (fun e' hm => hes e' (List.mem_cons_of_mem _ hm))
    have hstep : ExtDecrease ONH X u st st1 := by
      intro z hz
      by_cases hze : z = D.dst e
      · subst hze
        by_cases hem : st.emitted (D.dst e) = ⊤
        · have h1 := hd.2.2.2.2.1 hem; change st1.tent (D.dst e) = _ at h1
          rcases le_total (st.tent (D.dst e)) ((d + D.len e : ℝ) : WithTop ℝ) with hle | hle
          · left; rw [h1, min_eq_left hle]
          · right; rw [h1, min_eq_right hle]
            exact ⟨y, e, hy, hes e (List.mem_cons_self ..), rfl, WithTop.coe_le_coe.mpr (by linarith)⟩
        · left; exact hd.2.2.2.2.2.1 hem
      · left; exact hd.2.2.2.1 z hze
    simp only [relaxOutAdj, Comp.bind_val', Comp.realAdd_val]
    exact extDecrease_trans hstep hrec (le_refl u)

/-- Helper: if `z` is below child `c1` and `y` is below child `c2` of `X` with `idx c1 < idx c2`,
then any arc `e` from `y` to `z` has length `≥ ONH.nu X` (by `ONH.childOrder_topo`)! -/
theorem light_arc_backward_ge_nu {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {X c1 c2 : Fin ONH.K} (hXI : ONH.isInternal X = true)
    (hp1 : ONH.forest.parent c1 = some X) (hp2 : ONH.forest.parent c2 = some X)
    (hidx : (ONH.childOrder X).idxOf c1 < (ONH.childOrder X).idxOf c2)
    {y z : Fin D.N} (hy : ONH.forest.IsAncestor c2 (ONH.leaf y))
    (hz : ONH.forest.IsAncestor c1 (ONH.leaf z))
    {e : Fin D.M} (he : e ∈ D.outAdj y) (hdst : D.dst e = z) :
    ONH.nu X ≤ D.len e := by
  by_contra hlt
  push Not at hlt
  have hne : c2 ≠ c1 := fun h => by subst h; omega
  have hsrc : D.src e = y := (D.outAdj_mem y e).mp he
  have hlt_idx := ONH.childOrder_topo X c2 c1 e hXI hp2 hp1 hne (hsrc ▸ hy) (hdst ▸ hz) hlt
  omega

/-- Bundled structural, locality, clean-before, alignment, and amortized cost postcondition of `visitNode`. -/
structure VisitNodePost {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (env : ClipEnv ONH) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
    (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
    (onStack : Fin ONH.K → Prop) [DecidablePred onStack]
    (st' : EvalState ONH hN) (cost : ℕ) : Prop where
  ex : ∃ (cuts' : Finset ℕ) (ghost' : GhostState ONH),
    StructInv ONH cuts' st' onStack ∧
    GhostInv ONH st' ghost' onStack ∧
    cuts ⊆ cuts' ∧
    (∀ c ∈ cuts', c ∈ cuts ∨ (ONH.leafLo X < c ∧ c < ONH.leafHi X)) ∧
    (∀ w, ¬ ONH.forest.IsAncestor X w →
      st'.status w = st.status w ∧ ghost'.clipPt w = ghost.clipPt w ∧
      ghost'.regd w = ghost.regd w ∧ ghost'.unregBound w = ghost.unregBound w) ∧
    (∀ w cPt, ONH.forest.IsAncestor X w → ghost'.clipPt w = some cPt →
      ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v = hi ∧ cPt = hi)) ∧
    (∀ y, ¬ ONH.forest.IsAncestor X (ONH.leaf y) → st'.emitted y = st.emitted y) ∧
    (∀ y, st'.tent y ≤ st.tent y) ∧
    (∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → st'.emitted y = (d : WithTop ℝ)) ∧
    (∀ w, st.status w = .retired → st'.status w = .retired) ∧
    (∀ w, st.status w ≠ .unopened → st'.status w ≠ .unopened) ∧
    (∀ y (t : ℝ), (t : WithTop ℝ) ≤ st.tent y → t ≤ u → (t : WithTop ℝ) ≤ st'.tent y) ∧
    ExtDecrease ONH X u st st' ∧
    (∀ x, ActiveUnder st' X x → (v : WithTop ℝ) ≤ st'.tent x ∨ cap < st'.tent x) ∧
    (∀ sl' ex' ps', st'.status X = .live sl' ex' ps' →
      v ≤ ex' ∧ (v : WithTop ℝ) ≤ cap ∧
      sl' ≤ ex' ∧ (sl' : WithTop ℝ) ≤ cap ∧ (ghost'.clipPt X).getD sl' = v ∧
      sl' ≤ v ∧ v < sl' + ONH.nu X ∧
      (∀ sl ex ps, st.status X = .live sl ex ps → ex' = ex) ∧
      (st.status X = .unopened → ex' < v + ONH.S X) ∧
      ParentAlign ONH X sl' ex' parentB) ∧
    (st.status X = .unopened →
      (∃ x : Fin D.N, ONH.forest.IsAncestor X (ONH.leaf x) ∧
        ∃ z : ℝ, st.tent x = (z : WithTop ℝ) ∧ u ≤ z ∧ z < v ∧ (z : WithTop ℝ) ≤ cap) →
      st'.status X ≠ .unopened) ∧
    ((cost : ℝ) + evalPot ONH st' ghost' onStack ≤ evalPot ONH st ghost onStack + 5015)

/-- Child-visit specification assumed by `scanZipper_struct_cost` and `visitSlots_struct_cost`
(discharged by the induction hypothesis in `visitNode_struct_cost`). -/
def VisitChildSpec {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (env : ClipEnv ONH) (X : Fin ONH.K)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN)) : Prop :=
  ∀ (c : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (bX : ℝ)
    (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
    (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
    ONH.forest.parent c = some X →
    u < v →
    StructInv ONH cuts st onStack →
    GhostInv ONH st ghost onStack →
    ¬ onStack c →
    (∀ A, ONH.forest.IsAncestor A c → A ≠ c → onStack A) →
    (∀ A, ONH.forest.IsAncestor A c → A ≠ c → st.status A ≠ .unopened) →
    (∀ w, ONH.forest.IsAncestor c w → w ≠ c → ¬ onStack w) →
    (∀ w cPt, ONH.forest.IsAncestor c w → ghost.clipPt w = some cPt →
      ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo) →
    CleanBefore st c u →
    ValidWindow env v cap (some bX) →
    (∀ sl ex ps, st.status c = .live sl ex ps →
      ParentAlign ONH c sl ex (some bX) ∧ (ghost.clipPt c).getD sl = u ∧ (u : WithTop ℝ) ≤ cap) →
    (st.status c = .unopened → ExactInterval D.N cuts (ONH.leafLo c) (ONH.leafHi c)) →
    VisitNodePost ONH env c u v cap (some bX) cuts st ghost onStack
      (visitChild c u v cap (some bX) st).val (visitChild c u v cap (some bX) st).cost

/-- Zipper-frame ghost invariant for `doneRev` (already scanned in `[u', v')`) and `todo` (remaining). -/
structure ZipperGhost {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (X : Fin ONH.K) (slotLo b u' v' : ℝ) (cap' : WithTop ℝ)
    (st : EvalState ONH hN) (ghost : GhostState ONH)
    (doneRev todo : List (EvalPiece ONH.K)) : Prop where
  done_ghost : PiecesGhostValid ONH X slotLo st ghost doneRev
  done_align : ∀ c, .reg c ∈ doneRev → ∀ sl ex ps, st.status c = .live sl ex ps →
    ParentAlign ONH c sl ex (some b) ∧ (ghost.clipPt c).getD sl = v' ∧ (v' : WithTop ℝ) ≤ cap' ∧ sl ≤ v' ∧ v' < sl + ONH.nu c ∧ v' ≤ ex
  done_clean : ∀ p ∈ doneRev, match p with
    | .reg c => ∀ x, ActiveUnder st c x → (v' : WithTop ℝ) ≤ st.tent x ∨ cap' < st.tent x
    | .unreg lo hi => ∀ x, runLeafLo ONH X lo ≤ (ONH.leafPos x).val → (ONH.leafPos x).val < runLeafHi ONH X hi →
        (v' : WithTop ℝ) ≤ st.tent x ∨ cap' < st.tent x
  todo_reg : ∀ c, .reg c ∈ todo →
    (∃ sl ex ps, st.status c = .live sl ex ps ∧ slotLo ≤ ex ∧
      ParentAlign ONH c sl ex (some b) ∧ (ghost.clipPt c).getD sl = u' ∧ (u' : WithTop ℝ) ≤ cap') ∨
    (st.status c = .unopened ∧ ∃ x : Fin D.N, ONH.forest.IsAncestor c (ONH.leaf x) ∧
      ∃ z : ℝ, st.tent x = (z : WithTop ℝ) ∧ u' ≤ z ∧ z < v' ∧ (z : WithTop ℝ) ≤ cap')
  todo_unreg : ∀ lo hi, .unreg lo hi ∈ todo →
    (∀ (t : ℕ) (ht : t < (ONH.childOrder X).length), lo ≤ t → t ≤ hi →
      ghost.regd ((ONH.childOrder X)[t]'ht) = false) ∧
    slotLo ≤ ghost.unregBound X lo hi ∧
    ∃ x : Fin D.N, runLeafLo ONH X lo ≤ (ONH.leafPos x).val ∧
      (ONH.leafPos x).val < runLeafHi ONH X hi ∧
      st.tent x ≤ (ghost.unregBound X lo hi : WithTop ℝ)

/-- Helper: `PiecesValid` is preserved under inserting cuts strictly outside `[leafLo X, leafHi X)` —
or specifically under `cuts ⊆ cuts'` with new cuts only inside a single child `c`'s interval! -/
theorem exactInterval_of_cuts_inside_disjoint {N : ℕ} {cuts cuts' : Finset ℕ}
    {lo hi cLo cHi : ℕ} (hex : ExactInterval N cuts lo hi)
    (hsub : cuts ⊆ cuts') (hnew : ∀ k ∈ cuts', k ∈ cuts ∨ (cLo < k ∧ k < cHi))
    (hdisj : cHi ≤ lo ∨ hi ≤ cLo) :
    ExactInterval N cuts' lo hi := by
  refine ⟨hex.1, hex.2.1, ?_, ?_, ?_⟩
  · rcases hex.2.2.1 with h0 | hm; exact Or.inl h0; exact Or.inr (hsub hm)
  · rcases hex.2.2.2.1 with hN | hm; exact Or.inl hN; exact Or.inr (hsub hm)
  · intro k hk ⟨hk1, hk2⟩
    rcases hnew k hk with hm | ⟨_, _⟩
    · exact hex.2.2.2.2 k hm ⟨hk1, hk2⟩
    · omega

theorem rangeMin_key_spec {k : ℕ} (keys : Fin k → WithTop ℝ) {lo hi : ℕ}
    (hlo : lo < hi) (hhi : hi ≤ k) :
    let ke := rangeMin keys lo hi hlo hhi
    (∀ j : Fin k, lo ≤ j.val → j.val < hi → ke.key ≤ keys j) ∧
    (lo ≤ ke.idx.val ∧ ke.idx.val < hi) ∧
    ke.key = keys ke.idx := by
  obtain ⟨j0, hj1, hj2, heq⟩ := rangeMin_mem keys hlo hhi
  refine ⟨fun j h1 h2 => ?_, ?_, ?_⟩
  · rcases (KeyEntry.le_iff _ _).mp (rangeMin_le keys hlo hhi j h1 h2) with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  · rw [heq]; exact ⟨hj1, hj2⟩
  · rw [heq]

/-- Node `w` lies in the subtree of piece `p` of `X`. -/
def pieceAnc {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K) : EvalPiece ONH.K → Fin ONH.K → Prop
  | .reg c, w => ONH.forest.IsAncestor c w
  | .unreg l r, w => ∃ (t : ℕ) (ht : t < (ONH.childOrder X).length),
      l ≤ t ∧ t ≤ r ∧ ONH.forest.IsAncestor ((ONH.childOrder X)[t]'ht) w


end SSSP.Evaluation
