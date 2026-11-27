import SSSP.Evaluation.SlotDefs

/-!
# Structural, SFM, and Feasibility Invariants and Primitive Step Specs
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SSSP.Evaluation

open SSSP.Model SSSP.Primitives

/-! ## Section 5: Structural & SFM Invariants (`StructInv`, `CleanBefore`) and Primitive Step Specs -/

/-- For a non-internal node `u`, `u = ONH.leaf (ONH.rep u)`. -/
theorem leaf_rep_eq_of_not_internal {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {u : Fin ONH.K} (hnot : ONH.isInternal u = false) :
    ONH.leaf (ONH.rep u) = u := by
  have hmem : u ∈ Set.range ONH.leaf := by
    by_contra h
    have := (ONH.isInternal_iff u).mpr h
    rw [hnot] at this; exact Bool.noConfusion this
  obtain ⟨x, rfl⟩ := hmem
  rw [ONH.rep_leaf x]

/-- For a leaf `ONH.leaf x`, `ONH.isInternal (ONH.leaf x) = false`. -/
theorem isInternal_leaf_false {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (x : Fin D.N) :
    ONH.isInternal (ONH.leaf x) = false := by
  cases h : ONH.isInternal (ONH.leaf x) with
  | false => rfl
  | true => exact absurd ⟨x, rfl⟩ ((ONH.isInternal_iff _).mp h)

/-- An internal node `X` has at least two children in `ONH.childOrder X`. -/
theorem childOrder_length_ge_two {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {X : Fin ONH.K} (hXI : ONH.isInternal X = true) :
    2 ≤ (ONH.childOrder X).length := by
  have hdeg := ONH.internal_deg_ge_two X hXI
  rw [← List.toFinset_card_of_nodup (ONH.childOrder_nodup X)]
  have heq : (ONH.childOrder X).toFinset =
      Finset.univ.filter (fun c : Fin ONH.K => ONH.forest.parent c = some X) := by
    ext c; simp [ONH.childOrder_mem]
  rw [heq]; exact hdeg

/-- Any leaf below `ONH.leaf x` equals `x`. -/
theorem eq_of_isAncestor_leaf {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {x y : Fin D.N}
    (ha : ONH.forest.IsAncestor (ONH.leaf x) (ONH.leaf y)) : y = x := by
  by_contra hne
  have hne_l : ONH.leaf y ≠ ONH.leaf x := fun h => hne (ONH.leaf_inj h)
  have hlt : ONH.forest.depth (ONH.leaf x) < ONH.forest.depth (ONH.leaf y) := by
    rcases lt_or_eq_of_le ha.1 with h | h
    · exact h
    · exfalso; apply hne_l
      have := ha.2; rw [h, ONH.forest.ancestorAt_depth] at this; exact this
  set w := ONH.forest.ancestorAt (ONH.leaf y) (ONH.forest.depth (ONH.leaf x) + 1)
  have hdw : ONH.forest.depth w = ONH.forest.depth (ONH.leaf x) + 1 := ONH.forest.depth_ancestorAt (by omega)
  have haw : ONH.forest.IsAncestor w (ONH.leaf y) := ONH.forest.isAncestor_ancestorAt (by omega)
  cases hpw : ONH.forest.parent w with
  | none => have := ONH.forest.depth_root w hpw; omega
  | some p =>
    have hdp := ONH.forest.depth_parent w p hpw
    have hpeq := ONH.forest.isAncestor_of_eq_depth
      (ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpw) haw) ha (by omega)
    exact ONH.leaf_is_leaf x w (hpeq ▸ hpw)

/-- Exact leaf-position interval `[lo, hi)` of a run `[loIdx, hiIdx]` of `X`. -/
def runLeafLo {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K) (loIdx : ℕ) : ℕ :=
  if h : loIdx < (ONH.childOrder X).length then ONH.leafLo ((ONH.childOrder X)[loIdx]'h) else 0

def runLeafHi {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K) (hiIdx : ℕ) : ℕ :=
  if h : hiIdx < (ONH.childOrder X).length then ONH.leafHi ((ONH.childOrder X)[hiIdx]'h) else 0

/-- For an internal node `X` and `lo ≤ hi < d`, `[runLeafLo X lo, runLeafHi X hi)` is the exact union
of the leaf intervals of `(childOrder X)[t]` for `t ∈ [lo, hi]`. -/
theorem runLeaf_spec {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {X : Fin ONH.K} (hXI : ONH.isInternal X = true) :
    ∀ {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < (ONH.childOrder X).length),
      runLeafLo ONH X lo < runLeafHi ONH X hi ∧
      runLeafHi ONH X hi ≤ D.N ∧
      (∀ x : Fin D.N,
        (runLeafLo ONH X lo ≤ (ONH.leafPos x).val ∧ (ONH.leafPos x).val < runLeafHi ONH X hi) ↔
        ∃ (t : ℕ) (ht : t < (ONH.childOrder X).length),
          lo ≤ t ∧ t ≤ hi ∧ ONH.forest.IsAncestor ((ONH.childOrder X)[t]'ht) (ONH.leaf x)) := by
  have hpos : 0 < (ONH.childOrder X).length := by have := childOrder_length_ge_two ONH hXI; omega
  have hcc := ONH.leafInterval_children X hXI hpos
  -- Prove by induction on `k = hi - lo`!
  have hgen : ∀ (k lo : ℕ) (hhi : lo + k < (ONH.childOrder X).length),
      let hi := lo + k
      ONH.leafLo ((ONH.childOrder X)[lo]'(by omega)) < ONH.leafHi ((ONH.childOrder X)[hi]'hhi) ∧
      ONH.leafHi ((ONH.childOrder X)[hi]'hhi) ≤ D.N ∧
      (∀ x : Fin D.N,
        (ONH.leafLo ((ONH.childOrder X)[lo]'(by omega)) ≤ (ONH.leafPos x).val ∧
         (ONH.leafPos x).val < ONH.leafHi ((ONH.childOrder X)[hi]'hhi)) ↔
        ∃ (t : ℕ) (ht : t < (ONH.childOrder X).length),
          lo ≤ t ∧ t ≤ hi ∧ ONH.forest.IsAncestor ((ONH.childOrder X)[t]'ht) (ONH.leaf x)) := by
    intro k
    induction k with
    | zero =>
      intro lo hhi
      simp only [add_zero]
      have hb := ONH.leafInterval_bounds ((ONH.childOrder X)[lo]'hhi)
      refine ⟨hb.1, hb.2, fun x => ?_⟩
      rw [← ONH.leafInterval_mem]
      constructor
      · intro ha; exact ⟨lo, hhi, le_refl _, by omega, ha⟩
      · rintro ⟨t, ht, h1, h2, ha⟩
        have hteq : t = lo := by omega
        subst hteq; exact ha
    | succ k ih =>
      intro lo hhi
      have hidx : lo + (k + 1) = lo + k + 1 := by omega
      simp only [hidx]
      have hrec := ih lo (by omega)
      have hmid : ONH.leafHi ((ONH.childOrder X)[lo + k]'(by omega)) =
          ONH.leafLo ((ONH.childOrder X)[lo + k + 1]'hhi) :=
        hcc.2.2 (lo + k) hhi
      have hblast := ONH.leafInterval_bounds ((ONH.childOrder X)[lo + k + 1]'hhi)
      refine ⟨by omega, hblast.2, fun x => ?_⟩
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hlt : (ONH.leafPos x).val < ONH.leafHi ((ONH.childOrder X)[lo + k]'(by omega))
        · obtain ⟨t, ht, ht1, ht2, ha⟩ := (hrec.2.2 x).mp ⟨h1, hlt⟩
          exact ⟨t, ht, ht1, by omega, ha⟩
        · refine ⟨lo + k + 1, hhi, by omega, le_refl _, ?_⟩
          exact (ONH.leafInterval_mem _ x).mpr ⟨by omega, h2⟩
      · rintro ⟨t, ht, ht1, ht2, ha⟩
        by_cases hteq : t = lo + k + 1
        · subst hteq
          have hm := (ONH.leafInterval_mem _ x).mp ha
          exact ⟨by omega, hm.2⟩
        · have hm := (hrec.2.2 x).mpr ⟨t, ht, ht1, by omega, ha⟩
          exact ⟨hm.1, by omega⟩
  intro lo hi hlo hhi
  have h := hgen (hi - lo) lo (by omega)
  have heq : lo + (hi - lo) = hi := by omega
  simp only [runLeafLo, runLeafHi, show lo < (ONH.childOrder X).length by omega, hhi, ↓reduceDIte]
  simpa only [heq] using h

/-- `[lo, hi)` is an exact live SFM interval under `cuts` (no interior cuts, both endpoints cut or boundary). -/
def ExactInterval (N : ℕ) (cuts : Finset ℕ) (lo hi : ℕ) : Prop :=
  lo < hi ∧ hi ≤ N ∧
  (lo = 0 ∨ lo ∈ cuts) ∧
  (hi = N ∨ hi ∈ cuts) ∧
  (∀ c ∈ cuts, ¬ (lo < c ∧ c < hi))

theorem specFindMin_of_exactInterval {N : ℕ} {keys : Fin N → WithTop ℝ}
    {cuts : Finset ℕ} {lo hi : ℕ} (hex : ExactInterval N cuts lo hi)
    (p : Fin N) (hp : p.val = lo) :
    specFindMin keys cuts p = rangeMin keys lo hi hex.1 hex.2.1 := by
  unfold specFindMin
  have hlo : intervalLo cuts p.val = lo := by
    rw [hp]
    exact intervalLo_eq_of_bounds (le_refl lo) hex.2.2.1 (fun c hc ⟨h1, h2⟩ => by omega)
  have hhi : intervalHi N cuts p.val p.isLt = hi := by
    have hplt : p.val < hi := by rw [hp]; exact hex.1
    exact intervalHi_eq_of_bounds p.isLt hplt hex.2.1 hex.2.2.2.1
      (fun c hc ⟨h1, h2⟩ => hex.2.2.2.2 c hc ⟨by rw [← hp]; exact h1, h2⟩)
  have hcongr : ∀ {l1 r1 l2 r2 : ℕ} (a1 : l1 < r1) (a2 : r1 ≤ N) (a3 : l2 < r2) (a4 : r2 ≤ N),
      l1 = l2 → r1 = r2 → rangeMin keys l1 r1 a1 a2 = rangeMin keys l2 r2 a3 a4 := by
    intro l1 r1 l2 r2 _ _ _ _ hl hr; subst hl; subst hr; rfl
  exact hcongr _ _ hex.1 hex.2.1 hlo hhi

theorem exactInterval_split {N : ℕ} {cuts : Finset ℕ} {lo mid hi : ℕ}
    (hex : ExactInterval N cuts lo hi) (h1 : lo < mid) (h2 : mid < hi) :
    0 < mid ∧ mid < N ∧ mid ∉ cuts ∧
    ExactInterval N (insert mid cuts) lo mid ∧
    ExactInterval N (insert mid cuts) mid hi := by
  have hmid_pos : 0 < mid := by omega
  have hmid_lt : mid < N := by have := hex.2.1; omega
  have hmid_not : mid ∉ cuts := fun hm => hex.2.2.2.2 mid hm ⟨h1, h2⟩
  refine ⟨hmid_pos, hmid_lt, hmid_not, ?_, ?_⟩
  · refine ⟨h1, by omega, ?_, Or.inr (Finset.mem_insert_self _ _), ?_⟩
    · rcases hex.2.2.1 with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (Finset.mem_insert_of_mem hm)
    · intro c hc ⟨hc1, hc2⟩
      rcases Finset.mem_insert.mp hc with rfl | hm
      · omega
      · exact hex.2.2.2.2 c hm ⟨hc1, by omega⟩
  · refine ⟨h2, hex.2.1, Or.inr (Finset.mem_insert_self _ _), ?_, ?_⟩
    · rcases hex.2.2.2.1 with hN | hm
      · exact Or.inl hN
      · exact Or.inr (Finset.mem_insert_of_mem hm)
    · intro c hc ⟨hc1, hc2⟩
      rcases Finset.mem_insert.mp hc with rfl | hm
      · omega
      · exact hex.2.2.2.2 c hm ⟨by omega, hc2⟩

theorem exactInterval_insert_disjoint {N : ℕ} {cuts : Finset ℕ} {lo hi pos : ℕ}
    (hex : ExactInterval N cuts lo hi) (hdisj : pos ≤ lo ∨ hi ≤ pos) :
    ExactInterval N (insert pos cuts) lo hi := by
  refine ⟨hex.1, hex.2.1, ?_, ?_, ?_⟩
  · rcases hex.2.2.1 with h0 | hm
    · exact Or.inl h0
    · exact Or.inr (Finset.mem_insert_of_mem hm)
  · rcases hex.2.2.2.1 with hN | hm
    · exact Or.inl hN
    · exact Or.inr (Finset.mem_insert_of_mem hm)
  · intro c hc ⟨hc1, hc2⟩
    rcases Finset.mem_insert.mp hc with rfl | hm
    · omega
    · exact hex.2.2.2.2 c hm ⟨hc1, hc2⟩

/-- Child index bounds of a piece in `X`'s topological child list. -/
def pieceLoIdx {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K) : EvalPiece ONH.K → ℕ
  | .reg c => (ONH.childOrder X).idxOf c
  | .unreg lo _ => lo

def pieceHiIdx {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K) : EvalPiece ONH.K → ℕ
  | .reg c => (ONH.childOrder X).idxOf c
  | .unreg _ hi => hi

/-- Well-formedness of a piece list `pieces` for a live internal node `X`. -/
structure PiecesValid {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (X : Fin ONH.K) (cuts : Finset ℕ) (st : EvalState ONH hN) (pieces : List (EvalPiece ONH.K)) : Prop where
  wf : ∀ p ∈ pieces, match p with
    | .reg c => ONH.forest.parent c = some X
    | .unreg lo hi => lo ≤ hi ∧ hi < (ONH.childOrder X).length
  ordered : pieces.Pairwise (fun p1 p2 => pieceHiIdx ONH X p1 < pieceLoIdx ONH X p2)
  unreg_exact : ∀ lo hi, .unreg lo hi ∈ pieces →
    ExactInterval D.N cuts (runLeafLo ONH X lo) (runLeafHi ONH X hi) ∧
    (∀ (t : ℕ) (ht : t < (ONH.childOrder X).length), lo ≤ t → t ≤ hi →
      st.status ((ONH.childOrder X)[t]'ht) = .unopened)
  reg_exact : ∀ c, .reg c ∈ pieces →
    st.status c = .unopened → ExactInterval D.N cuts (ONH.leafLo c) (ONH.leafHi c)
  cover : ∀ c, ONH.forest.parent c = some X →
    st.status c = .retired ∨
    .reg c ∈ pieces ∨
    ∃ lo hi, .unreg lo hi ∈ pieces ∧ lo ≤ (ONH.childOrder X).idxOf c ∧ (ONH.childOrder X).idxOf c ≤ hi

/-- Leaf `x` is active below `C` if `C` is an ancestor of `ONH.leaf x` and no node along the path
from `C` to `ONH.leaf x` (inclusive) is `.retired`. -/
def ActiveUnder {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (C : Fin ONH.K) (x : Fin D.N) : Prop :=
  ONH.forest.IsAncestor C (ONH.leaf x) ∧
  ∀ w : Fin ONH.K, ONH.forest.IsAncestor C w → ONH.forest.IsAncestor w (ONH.leaf x) →
    st.status w ≠ .retired

/-- Every active leaf below `C` has tentative value `≥ u`. -/
def CleanBefore {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (C : Fin ONH.K) (u : ℝ) : Prop :=
  ∀ x : Fin D.N, ActiveUnder st C x → (u : WithTop ℝ) ≤ st.tent x

/-- Pure structural & SFM invariant maintained throughout evaluation (independent of `sources`).
Nodes satisfying `onStack` are currently open on the active recursion stack (their `PiecesValid`
is maintained externally in the active `scanZipper`/`visitSlots` frame until written back). -/
structure StructInv {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (cuts : Finset ℕ) (st : EvalState ONH hN) (onStack : Fin ONH.K → Prop) : Prop where
  vc : ValidCuts D.N cuts
  sfm_valid : splitFindminSFM.Valid st.sfm (fun p => st.tent (ONH.posLeaf p)) cuts
  emit_iff_leaf_ret : ∀ x : Fin D.N, st.emitted x ≠ ⊤ ↔ st.status (ONH.leaf x) = .retired
  emit_relaxed : ∀ (x : Fin D.N) (d : ℝ), st.emitted x = (d : WithTop ℝ) →
    ∀ e ∈ D.outAdj x, st.emitted (D.dst e) ≠ ⊤ ∨
      st.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ)
  leaf_never_live : ∀ (x : Fin D.N) (s e : ℝ) (ps : List (EvalPiece ONH.K)),
    st.status (ONH.leaf x) ≠ .live s e ps
  unopened_desc : ∀ u w : Fin ONH.K, st.status u = .unopened →
    ONH.forest.IsAncestor u w → st.status w = .unopened
  root_unopened_exact : ∀ r ∈ ONH.rootOrder, st.status r = .unopened →
    ExactInterval D.N cuts (ONH.leafLo r) (ONH.leafHi r)
  live_valid : ∀ (X : Fin ONH.K) (slotLo expiry : ℝ) (pieces : List (EvalPiece ONH.K)),
    ¬ onStack X →
    st.status X = .live slotLo expiry pieces →
    ONH.isInternal X = true ∧
    PiecesValid ONH X cuts st pieces

theorem structInv_mono_stack {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {cuts : Finset ℕ} {st : EvalState ONH hN} {s1 s2 : Fin ONH.K → Prop}
    (hinv : StructInv ONH cuts st s1) (hsub : ∀ u, s1 u → s2 u) :
    StructInv ONH cuts st s2 :=
  { vc := hinv.vc
    sfm_valid := hinv.sfm_valid
    emit_iff_leaf_ret := hinv.emit_iff_leaf_ret
    emit_relaxed := hinv.emit_relaxed
    leaf_never_live := hinv.leaf_never_live
    unopened_desc := hinv.unopened_desc
    root_unopened_exact := hinv.root_unopened_exact
    live_valid := fun X sl ex ps hnot hs => hinv.live_valid X sl ex ps (fun h => hnot (hsub X h)) hs }

/-- Feasibility & permanent-cap soundness invariant (dependent on `sources`). -/
structure FeasInv {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (sources : List (Fin phys.n × ℝ)) (st : EvalState ONH hN) : Prop where
  tent_feas : ∀ x : Fin D.N, targetDist phys sources (D.proj x) ≤ st.tent x
  emit_feas : ∀ x : Fin D.N, targetDist phys sources (D.proj x) ≤ st.emitted x
  live_expiry_feas : ∀ (X : Fin ONH.K) (slotLo expiry : ℝ) (pieces : List (EvalPiece ONH.K)),
    st.status X = .live slotLo expiry pieces →
    ∀ x : Fin D.N, ONH.forest.IsAncestor X (ONH.leaf x) →
      targetDist phys sources (D.proj x) ≤ (expiry : WithTop ℝ)

/-- Helper: two nodes that are neither ancestor of the other have disjoint leaf intervals! -/
theorem leafInterval_disjoint_of_incomparable {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {u v : Fin ONH.K}
    (h1 : ¬ ONH.forest.IsAncestor u v) (h2 : ¬ ONH.forest.IsAncestor v u) :
    ONH.leafHi u ≤ ONH.leafLo v ∨ ONH.leafHi v ≤ ONH.leafLo u := by
  have hbu := ONH.leafInterval_bounds u
  have hbv := ONH.leafInterval_bounds v
  by_contra h
  push Not at h
  -- Then `max (leafLo u) (leafLo v) < min (leafHi u) (leafHi v)`, so some leaf `x` lies in both!
  set p := max (ONH.leafLo u) (ONH.leafLo v)
  have hp_lt : p < D.N := by omega
  set x := ONH.posLeaf ⟨p, hp_lt⟩
  have hpx : (ONH.leafPos x).val = p := by
    have := ONH.leafPos_posLeaf ⟨p, hp_lt⟩
    exact congrArg Fin.val this
  have hau : ONH.forest.IsAncestor u (ONH.leaf x) := (ONH.leafInterval_mem u x).mpr (by omega)
  have hav : ONH.forest.IsAncestor v (ONH.leaf x) := (ONH.leafInterval_mem v x).mpr (by omega)
  rcases le_total (ONH.forest.depth u) (ONH.forest.depth v) with hle | hle
  · have hanc : ONH.forest.IsAncestor u v := by
      have ha1 := ONH.forest.isAncestor_ancestorAt hle
      have hd1 := ONH.forest.depth_ancestorAt hle
      have htr := ONH.forest.isAncestor_trans ha1 hav
      have heq := ONH.forest.isAncestor_of_eq_depth htr hau (by omega)
      rwa [heq] at ha1
    exact h1 hanc
  · have hanc : ONH.forest.IsAncestor v u := by
      have ha1 := ONH.forest.isAncestor_ancestorAt hle
      have hd1 := ONH.forest.depth_ancestorAt hle
      have htr := ONH.forest.isAncestor_trans ha1 hau
      have heq := ONH.forest.isAncestor_of_eq_depth htr hav (by omega)
      rwa [heq] at ha1
    exact h2 hanc

/-- Helper: if `ONH.forest.IsAncestor a b`, then `[leafLo b, leafHi b) ⊆ [leafLo a, leafHi a)`. -/
theorem leafInterval_subset_of_anc {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {a b : Fin ONH.K}
    (hanc : ONH.forest.IsAncestor a b) :
    ONH.leafLo a ≤ ONH.leafLo b ∧ ONH.leafHi b ≤ ONH.leafHi a := by
  have hbb := ONH.leafInterval_bounds b
  have h1 : ONH.leafLo a ≤ ONH.leafLo b := by
    set x := ONH.posLeaf ⟨ONH.leafLo b, by omega⟩
    have hpx : (ONH.leafPos x).val = ONH.leafLo b := congrArg Fin.val (ONH.leafPos_posLeaf ⟨ONH.leafLo b, by omega⟩)
    have hbx : ONH.forest.IsAncestor b (ONH.leaf x) := (ONH.leafInterval_mem b x).mpr (by omega)
    have hax := (ONH.leafInterval_mem a x).mp (ONH.forest.isAncestor_trans hanc hbx)
    omega
  have h2 : ONH.leafHi b ≤ ONH.leafHi a := by
    set x := ONH.posLeaf ⟨ONH.leafHi b - 1, by omega⟩
    have hpx : (ONH.leafPos x).val = ONH.leafHi b - 1 := congrArg Fin.val (ONH.leafPos_posLeaf ⟨ONH.leafHi b - 1, by omega⟩)
    have hbx : ONH.forest.IsAncestor b (ONH.leaf x) := (ONH.leafInterval_mem b x).mpr (by omega)
    have hax := (ONH.leafInterval_mem a x).mp (ONH.forest.isAncestor_trans hanc hbx)
    omega
  exact ⟨h1, h2⟩

/-- Helper: `decreaseLeaf` preserves `StructInv`, `FeasInv`, `cuts`, and costs `≤ 5010`,
without increasing `splitFindminSFM.remCost`. -/
theorem decreaseLeaf_spec {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {cuts : Finset ℕ} {st : EvalState ONH hN} {onStack : Fin ONH.K → Prop}
    (hinv : StructInv ONH cuts st onStack)
    (y : Fin D.N) (val : WithTop ℝ) :
    let st' := (decreaseLeaf y val st).val
    StructInv ONH cuts st' onStack ∧
    st'.emitted = st.emitted ∧
    st'.status = st.status ∧
    (∀ z, z ≠ y → st'.tent z = st.tent z) ∧
    (st.emitted y = ⊤ → st'.tent y = min (st.tent y) val) ∧
    (st.emitted y ≠ ⊤ → st'.tent y = st.tent y) ∧
    (∀ z, st'.tent z ≤ st.tent z) ∧
    (decreaseLeaf y val st).cost ≤ 5010 ∧
    splitFindminSFM.remCost st'.sfm ≤ splitFindminSFM.remCost st.sfm := by
  unfold decreaseLeaf
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
  cases hem : st.emitted y with
  | coe d =>
    simp only [Comp.pure_val, Comp.pure_cost]
    refine ⟨hinv, trivial, trivial, fun _ _ => trivial, (fun h => by cases h), fun _ => trivial,
      fun _ => le_refl _, by omega, le_refl _⟩
  | top =>
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
      KeyEntry.compWithTopMin_val, KeyEntry.compWithTopMin_cost]
    have hdec_v := splitFindminSFM.decrease_valid st.sfm (fun p => st.tent (ONH.posLeaf p)) cuts
      (ONH.leafPos y) val hinv.vc hinv.sfm_valid
    have hdec_c := splitFindminSFM.decrease_cost st.sfm (fun p => st.tent (ONH.posLeaf p)) cuts
      (ONH.leafPos y) val hinv.vc hinv.sfm_valid
    have hkeys_eq : Function.update (fun p => st.tent (ONH.posLeaf p)) (ONH.leafPos y)
        (min (st.tent (ONH.posLeaf (ONH.leafPos y))) val) =
        fun p => Function.update st.tent y (min (st.tent y) val) (ONH.posLeaf p) := by
      funext p
      by_cases hp : p = ONH.leafPos y
      · subst hp; rw [Function.update_self, ONH.posLeaf_leafPos, Function.update_self]
      · have hne : ONH.posLeaf p ≠ y := fun h => hp (by rw [← h, ONH.leafPos_posLeaf])
        rw [Function.update_of_ne hp, Function.update_of_ne hne]
    rw [hkeys_eq] at hdec_v
    have hle_all : ∀ z, Function.update st.tent y (min (st.tent y) val) z ≤ st.tent z := by
      intro z; by_cases hzy : z = y
      · subst hzy; rw [Function.update_self]; exact min_le_left _ _
      · rw [Function.update_of_ne hzy]
    have hinv' : StructInv ONH cuts
        { st with
          sfm := (splitFindminSFM.decrease st.sfm (ONH.leafPos y) val).val
          tent := Function.update st.tent y (min (st.tent y) val) } onStack :=
      { vc := hinv.vc
        sfm_valid := hdec_v
        emit_iff_leaf_ret := hinv.emit_iff_leaf_ret
        emit_relaxed := fun x d hx e he => by
          rcases hinv.emit_relaxed x d hx e he with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ((hle_all (D.dst e)).trans h2)
        leaf_never_live := hinv.leaf_never_live
        unopened_desc := hinv.unopened_desc
        root_unopened_exact := hinv.root_unopened_exact
        live_valid := fun X sl ex ps hnot hs => by
          have ⟨hXI, hpv⟩ := hinv.live_valid X sl ex ps hnot hs
          exact ⟨hXI, ⟨hpv.wf, hpv.ordered, hpv.unreg_exact, hpv.reg_exact, hpv.cover⟩⟩ }
    have hdc := sfm_decCost_le
    refine ⟨hinv', trivial, trivial, fun z hz => Function.update_of_ne hz _ _,
      fun _ => Function.update_self _ _ _, (fun h => absurd rfl h), hle_all, by omega, hdec_c.2⟩

theorem decreaseLeaf_feas {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {cuts : Finset ℕ} {st : EvalState ONH hN} {onStack : Fin ONH.K → Prop}
    (hinv : StructInv ONH cuts st onStack) (hf : FeasInv ONH sources st)
    (y : Fin D.N) (val : WithTop ℝ) (hval : targetDist phys sources (D.proj y) ≤ val) :
    FeasInv ONH sources (decreaseLeaf y val st).val := by
  have hd := decreaseLeaf_spec hinv y val
  refine ⟨fun z => ?_, by rw [hd.2.1]; exact hf.emit_feas, by rw [hd.2.2.1]; exact hf.live_expiry_feas⟩
  by_cases hzy : z = y
  · subst hzy
    by_cases hem : st.emitted z = ⊤
    · rw [hd.2.2.2.2.1 hem]; exact le_min (hf.tent_feas z) hval
    · rw [hd.2.2.2.2.2.1 hem]; exact hf.tent_feas z
  · rw [hd.2.2.2.1 z hzy]; exact hf.tent_feas z

/-- Helper: `relaxOutAdj` relaxes every arc `e ∈ es` from timestamp `d`, preserving `StructInv`,
preserving `CleanBefore`, and costing `≤ 5015 * es.length`. -/
theorem relaxOutAdj_spec {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (d : ℝ) :
    ∀ (es : List (Fin D.M)) (cuts : Finset ℕ) (st : EvalState ONH hN) (onStack : Fin ONH.K → Prop),
      StructInv ONH cuts st onStack →
      let st' := (relaxOutAdj d es st).val
      StructInv ONH cuts st' onStack ∧
      st'.emitted = st.emitted ∧
      st'.status = st.status ∧
      (∀ z, st'.tent z ≤ st.tent z) ∧
      (∀ e ∈ es, st'.emitted (D.dst e) ≠ ⊤ ∨ st'.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ)) ∧
      (∀ z (u : ℝ), (u : WithTop ℝ) ≤ st.tent z →
        (∀ e ∈ es, D.dst e = z → u ≤ d + D.len e) → (u : WithTop ℝ) ≤ st'.tent z) ∧
      (relaxOutAdj d es st).cost ≤ 5015 * es.length ∧
      splitFindminSFM.remCost st'.sfm ≤ splitFindminSFM.remCost st.sfm := by
  intro es
  induction es with
  | nil =>
    intro cuts st onStack hinv
    exact ⟨hinv, rfl, rfl, fun _ => le_refl _, (fun _ h => by cases h),
      fun _ _ hu _ => hu, by simp [relaxOutAdj], le_refl _⟩
  | cons e rest ih =>
    intro cuts st onStack hinv
    have hd := decreaseLeaf_spec hinv (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ)
    set st1 := (decreaseLeaf (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ) st).val
    have hrec := ih cuts st1 onStack hd.1
    simp only [relaxOutAdj, Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost,
      List.length_cons]
    refine ⟨hrec.1, hrec.2.1.trans hd.2.1, hrec.2.2.1.trans hd.2.2.1,
      fun z => (hrec.2.2.2.1 z).trans (hd.2.2.2.2.2.2.1 z), ?_, ?_, ?_,
      hrec.2.2.2.2.2.2.2.trans hd.2.2.2.2.2.2.2.2⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hr
      · by_cases hem : st.emitted (D.dst e') = ⊤
        · right
          refine (hrec.2.2.2.1 (D.dst e')).trans ?_
          have h1 := hd.2.2.2.2.1 hem
          change st1.tent (D.dst e') = _ at h1
          rw [h1]; exact min_le_right _ _
        · left; rw [hrec.2.1, hd.2.1]; exact hem
      · exact hrec.2.2.2.2.1 e' hr
    · intro z u hu hall
      apply hrec.2.2.2.2.2.1 z u
      · by_cases hzy : z = D.dst e
        · rw [hzy] at hu ⊢
          by_cases hem : st.emitted (D.dst e) = ⊤
          · have h1 := hd.2.2.2.2.1 hem; change st1.tent (D.dst e) = _ at h1; rw [h1]
            exact le_min hu (WithTop.coe_le_coe.mpr (hall e (List.mem_cons_self ..) hzy.symm))
          · have h1 := hd.2.2.2.2.2.1 hem; change st1.tent (D.dst e) = _ at h1; rw [h1]; exact hu
        · have h1 := hd.2.2.2.1 z hzy; change st1.tent z = _ at h1; rw [h1]; exact hu
      · intro e' he' hdst; exact hall e' (List.mem_cons_of_mem _ he') hdst
    · have hc1 := hd.2.2.2.2.2.2.2.1
      have hc2 := hrec.2.2.2.2.2.2.1
      change 1 + ((decreaseLeaf (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ) st).cost +
        (relaxOutAdj d rest st1).cost) ≤ _
      omega

theorem relaxOutAdj_feas {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} (x : Fin D.N) (d : ℝ)
    (hd : targetDist phys sources (D.proj x) ≤ (d : WithTop ℝ)) :
    ∀ (es : List (Fin D.M)) (cuts : Finset ℕ) (st : EvalState ONH hN) (onStack : Fin ONH.K → Prop),
      StructInv ONH cuts st onStack → FeasInv ONH sources st →
      (∀ e ∈ es, D.src e = x) →
      FeasInv ONH sources (relaxOutAdj d es st).val := by
  intro es
  induction es with
  | nil => intro _ _ _ _ hf _; exact hf
  | cons e rest ih =>
    intro cuts st onStack hinv hf hsrc
    have hse : D.src e = x := hsrc e (List.mem_cons_self ..)
    have hval : targetDist phys sources (D.proj (D.dst e)) ≤ ((d + D.len e : ℝ) : WithTop ℝ) := by
      have htri := targetDist_le_add_dist phys sources (D.proj x) (D.proj (D.dst e))
      have harc : phys.dist (D.proj x) (D.proj (D.dst e)) ≤ (D.len e : WithTop ℝ) := by
        rw [← hse]; exact D.arc_feasible e
      refine htri.trans ((add_le_add hd harc).trans ?_)
      rw [← WithTop.coe_add]
    have hinv1 := (decreaseLeaf_spec hinv (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ)).1
    have hf1 := decreaseLeaf_feas hinv hf (D.dst e) ((d + D.len e : ℝ) : WithTop ℝ) hval
    simp only [relaxOutAdj, Comp.bind_val', Comp.realAdd_val]
    exact ih cuts _ onStack hinv1 hf1 (fun e' he' => hsrc e' (List.mem_cons_of_mem _ he'))

/-- Spec of `postExtOffers`: preserves `StructInv`, `FeasInv` (when offers are feasible),
and `CleanBefore` (when offers are `≥ u`), costing `≤ 5010 * offers.length`. -/
theorem postExtOffers_spec {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} :
    ∀ (offers : List (Fin D.N × ℝ)) (cuts : Finset ℕ) (st : EvalState ONH hN) (onStack : Fin ONH.K → Prop),
      StructInv ONH cuts st onStack →
      let st' := (postExtOffers offers st).val
      StructInv ONH cuts st' onStack ∧
      st'.emitted = st.emitted ∧
      st'.status = st.status ∧
      (∀ z, st'.tent z ≤ st.tent z) ∧
      (∀ x v, (x, v) ∈ offers → st'.emitted x ≠ ⊤ ∨ st'.tent x ≤ (v : WithTop ℝ)) ∧
      (∀ z (u : ℝ), (u : WithTop ℝ) ≤ st.tent z →
        (∀ v, (z, v) ∈ offers → u ≤ v) → (u : WithTop ℝ) ≤ st'.tent z) ∧
      (postExtOffers offers st).cost ≤ 5010 * offers.length ∧
      splitFindminSFM.remCost st'.sfm ≤ splitFindminSFM.remCost st.sfm := by
  intro offers
  induction offers with
  | nil =>
    intro cuts st onStack hinv
    exact ⟨hinv, rfl, rfl, fun _ => le_refl _, (fun _ _ h => by cases h),
      fun _ _ hu _ => hu, by simp [postExtOffers], le_refl _⟩
  | cons hd tl ih =>
    intro cuts st onStack hinv
    obtain ⟨x, v⟩ := hd
    have h1 := decreaseLeaf_spec hinv x (v : WithTop ℝ)
    set st1 := (decreaseLeaf x (v : WithTop ℝ) st).val
    have hrec := ih cuts st1 onStack h1.1
    simp only [postExtOffers, Comp.bind_val', Comp.bind_cost', List.length_cons]
    refine ⟨hrec.1, hrec.2.1.trans h1.2.1, hrec.2.2.1.trans h1.2.2.1,
      fun z => (hrec.2.2.2.1 z).trans (h1.2.2.2.2.2.2.1 z), ?_, ?_, ?_,
      hrec.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩
    · intro x' v' hm
      rcases List.mem_cons.mp hm with heq | htl
      · have hx' : x' = x := congrArg Prod.fst heq
        have hv' : v' = v := congrArg Prod.snd heq
        rw [hx', hv']
        by_cases hem : st.emitted x = ⊤
        · right
          refine (hrec.2.2.2.1 x).trans ?_
          have ht := h1.2.2.2.2.1 hem; change st1.tent x = _ at ht; rw [ht]; exact min_le_right _ _
        · left; rw [hrec.2.1, h1.2.1]; exact hem
      · exact hrec.2.2.2.2.1 x' v' htl
    · intro z u hu hall
      apply hrec.2.2.2.2.2.1 z u
      · by_cases hzx : z = x
        · subst hzx
          by_cases hem : st.emitted z = ⊤
          · have ht := h1.2.2.2.2.1 hem; change st1.tent z = _ at ht; rw [ht]
            exact le_min hu (WithTop.coe_le_coe.mpr (hall v (List.mem_cons_self ..)))
          · have ht := h1.2.2.2.2.2.1 hem; change st1.tent z = _ at ht; rw [ht]; exact hu
        · have ht := h1.2.2.2.1 z hzx; change st1.tent z = _ at ht; rw [ht]; exact hu
      · intro v' hv'; exact hall v' (List.mem_cons_of_mem _ hv')
    · have hc1 := h1.2.2.2.2.2.2.2.1
      have hc2 := hrec.2.2.2.2.2.2.1
      change (decreaseLeaf x (v : WithTop ℝ) st).cost + (postExtOffers tl st1).cost ≤ _
      omega

theorem postExtOffers_feas {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} :
    ∀ (offers : List (Fin D.N × ℝ)) (cuts : Finset ℕ) (st : EvalState ONH hN) (onStack : Fin ONH.K → Prop),
      StructInv ONH cuts st onStack → FeasInv ONH sources st →
      (∀ x v, (x, v) ∈ offers → targetDist phys sources (D.proj x) ≤ (v : WithTop ℝ)) →
      FeasInv ONH sources (postExtOffers offers st).val := by
  intro offers
  induction offers with
  | nil => intro _ _ _ _ hf _; exact hf
  | cons hd tl ih =>
    intro cuts st onStack hinv hf hall
    obtain ⟨x, v⟩ := hd
    have hinv1 := (decreaseLeaf_spec hinv x (v : WithTop ℝ)).1
    have hf1 := decreaseLeaf_feas hinv hf x (v : WithTop ℝ) (hall x v (List.mem_cons_self ..))
    simp only [postExtOffers, Comp.bind_val']
    exact ih cuts _ onStack hinv1 hf1 (fun x' v' hm => hall x' v' (List.mem_cons_of_mem _ hm))

/-- Spec of `queryRunMin`: returns the exact `rangeMin` over `[runLeafLo X lo, runLeafHi X hi)` in `≤ 5005` ops. -/
theorem queryRunMin_spec {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) {X : Fin ONH.K} (hXI : ONH.isInternal X = true)
    {cuts : Finset ℕ} {st : EvalState ONH hN} {onStack : Fin ONH.K → Prop}
    (hinv : StructInv ONH cuts st onStack)
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < (ONH.childOrder X).length)
    (hex : ExactInterval D.N cuts (runLeafLo ONH X lo) (runLeafHi ONH X hi)) :
    let ke := rangeMin (fun p => st.tent (ONH.posLeaf p))
      (runLeafLo ONH X lo) (runLeafHi ONH X hi) hex.1 hex.2.1
    (queryRunMin aux X lo st).val = some ke ∧
    (queryRunMin aux X lo st).cost ≤ 5005 := by
  have hlo_lt : lo < (ONH.childOrder X).length := by omega
  have hca := aux.childArr_spec X lo hlo_lt
  have hrlo : runLeafLo ONH X lo = ONH.leafLo ((ONH.childOrder X)[lo]'hlo_lt) := by
    simp [runLeafLo, hlo_lt]
  have hp_lt : ONH.leafLo ((ONH.childOrder X)[lo]'hlo_lt) < D.N := by
    have := ONH.leafInterval_bounds ((ONH.childOrder X)[lo]'hlo_lt); omega
  unfold queryRunMin
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, hca, hp_lt, ↓reduceDIte,
    Comp.pure_val, Comp.pure_cost]
  have hfm := splitFindminSFM.findMin_spec st.sfm (fun p => st.tent (ONH.posLeaf p)) cuts
    ⟨ONH.leafLo ((ONH.childOrder X)[lo]'hlo_lt), hp_lt⟩ hinv.vc hinv.sfm_valid
  have hfc := sfm_findCost_le
  refine ⟨?_, by omega⟩
  congr 1
  rw [hfm.1]
  exact specFindMin_of_exactInterval hex ⟨ONH.leafLo ((ONH.childOrder X)[lo]'hlo_lt), hp_lt⟩ hrlo.symm

/-- Spec of `splitRunAt`: isolates child `ci` containing `xMin` in `st.sfm`, posts boundary offers
`uL` / `uR` (both `≥ b`), preserves `StructInv` (for `onStack` containing all ancestors of `X`)
and `CleanBefore` at any threshold `≤ b`, and updates `cuts` ONLY strictly inside `(runLeafLo X lo, runLeafHi X hi)`. -/
theorem splitRunAt_spec {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) {X : Fin ONH.K} (hXI : ONH.isInternal X = true)
    {b z : ℝ} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < (ONH.childOrder X).length)
    {xMin : Fin D.N} (hx_in : runLeafLo ONH X lo ≤ (ONH.leafPos xMin).val ∧
      (ONH.leafPos xMin).val < runLeafHi ONH X hi)
    {cuts : Finset ℕ} {st : EvalState ONH hN} {onStack : Fin ONH.K → Prop}
    (hinv : StructInv ONH cuts st onStack)
    (hstack_anc : ∀ A, ONH.forest.IsAncestor A X → onStack A)
    (hX_not_unop : st.status X ≠ .unopened)
    (hex : ExactInterval D.N cuts (runLeafLo ONH X lo) (runLeafHi ONH X hi))
    (hunop : ∀ (t : ℕ) (ht : t < (ONH.childOrder X).length), lo ≤ t → t ≤ hi →
      st.status ((ONH.childOrder X)[t]'ht) = .unopened) :
    ∃ (t : ℕ) (ht : t < (ONH.childOrder X).length) (cuts' : Finset ℕ),
      lo ≤ t ∧ t ≤ hi ∧
      let ci := (ONH.childOrder X)[t]'ht
      ONH.forest.IsAncestor ci (ONH.leaf xMin) ∧
      (∀ c ∈ cuts', c ∈ cuts ∨ (runLeafLo ONH X lo < c ∧ c < runLeafHi ONH X hi)) ∧
      cuts ⊆ cuts' ∧
      let res := (splitRunAt aux X b z lo hi xMin st).val
      res.1 = (if lo < t then [.unreg lo (t - 1)] else []) ++ [.reg ci] ++
              (if t < hi then [.unreg (t + 1) hi] else []) ∧
      StructInv ONH cuts' res.2 onStack ∧
      res.2.emitted = st.emitted ∧
      res.2.status = st.status ∧
      (∀ w, res.2.tent w ≤ st.tent w) ∧
      (∀ w, ¬ (runLeafLo ONH X lo ≤ (ONH.leafPos w).val ∧ (ONH.leafPos w).val < runLeafHi ONH X hi) →
        res.2.tent w = st.tent w) ∧
      (∀ w (u : ℝ), (u : WithTop ℝ) ≤ st.tent w → u ≤ b → (u : WithTop ℝ) ≤ res.2.tent w) ∧
      ExactInterval D.N cuts' (ONH.leafLo ci) (ONH.leafHi ci) ∧
      (∀ hlt : lo < t,
        ExactInterval D.N cuts' (runLeafLo ONH X lo) (runLeafHi ONH X (t - 1)) ∧
        res.2.tent (ONH.rep ((ONH.childOrder X)[t - 1]'(by omega))) ≤
          ((max b (z + ONH.S ci + ONH.gap X (t - 1)) : ℝ) : WithTop ℝ)) ∧
      (∀ hlt : t < hi,
        ExactInterval D.N cuts' (runLeafLo ONH X (t + 1)) (runLeafHi ONH X hi) ∧
        res.2.tent (ONH.rep ((ONH.childOrder X)[t + 1]'(by omega))) ≤
          ((max b (z + ONH.S ci + ONH.gap X t) : ℝ) : WithTop ℝ)) ∧
      (splitRunAt aux X b z lo hi xMin st).cost + splitFindminSFM.remCost res.2.sfm ≤
        10100 * treeQueryOverhead + splitFindminSFM.remCost st.sfm := by
  obtain ⟨t, ht, ht1, ht2, hanc_ci⟩ := ((runLeaf_spec ONH hXI hlo hhi).2.2 xMin).mp hx_in
  set ci := (ONH.childOrder X)[t]'ht
  have hp_ci : ONH.forest.parent ci = some X := (ONH.childOrder_mem X ci).mp (List.getElem_mem ht)
  have hd_ci : ONH.forest.depth ci = ONH.forest.depth X + 1 := ONH.forest.depth_parent ci X hp_ci
  have hdep_le : ONH.forest.depth X + 1 ≤ ONH.forest.depth (ONH.leaf xMin) := by
    rw [← hd_ci]; exact hanc_ci.1
  have hla_eq : (aux.hIdx.queryLA (ONH.leaf xMin) (ONH.forest.depth X + 1) hdep_le).val = ci := by
    rw [TreeQueryIndex.queryLA_val]
    have hanc1 := ONH.forest.isAncestor_ancestorAt hdep_le
    have hd1 := ONH.forest.depth_ancestorAt hdep_le
    exact ONH.forest.isAncestor_of_eq_depth hanc1 hanc_ci (by omega)
  have hidx_eq : aux.childIdx ci = t := by
    rw [aux.childIdx_spec X ci hp_ci]
    have hm := List.getElem_mem ht
    have hlt := List.idxOf_lt_length_iff.mpr hm
    exact (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (List.getElem_idxOf hlt)
  have hpos_X : 0 < (ONH.childOrder X).length := by omega
  have hcc := ONH.leafInterval_children X hXI hpos_X
  have hb_ci := ONH.leafInterval_bounds ci
  have hlo_le_ci : runLeafLo ONH X lo ≤ ONH.leafLo ci := by
    by_cases hlt : lo < t
    · have h1 := runLeaf_spec ONH hXI (show lo ≤ t - 1 by omega) (show t - 1 < (ONH.childOrder X).length by omega)
      have hhi_prev : runLeafHi ONH X (t - 1) = ONH.leafLo ci := by
        simp only [runLeafHi, show t - 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
        have h2 := hcc.2.2 (t - 1) (by omega)
        have hteq : t - 1 + 1 = t := by omega
        simpa only [hteq] using h2
      omega
    · have heq : lo = t := by omega
      subst heq; simp [runLeafLo, ht, ci]
  have hci_le_hi : ONH.leafHi ci ≤ runLeafHi ONH X hi := by
    by_cases hlt : t < hi
    · have h1 := runLeaf_spec ONH hXI (show t + 1 ≤ hi by omega) hhi
      have hlo_next : ONH.leafHi ci = runLeafLo ONH X (t + 1) := by
        simp only [runLeafLo, show t + 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
        exact hcc.2.2 t (by omega)
      omega
    · have heq : hi = t := by omega
      subst heq; simp [runLeafHi, ht, ci]
  have hlo_lt_ci : lo < t → runLeafLo ONH X lo < ONH.leafLo ci := by
    intro hlt
    have h1 := (runLeaf_spec ONH hXI (show lo ≤ t - 1 by omega) (by omega)).1
    have hhi_prev : runLeafHi ONH X (t - 1) = ONH.leafLo ci := by
      simp only [runLeafHi, show t - 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
      have h2 := hcc.2.2 (t - 1) (by omega)
      have hteq : t - 1 + 1 = t := by omega
      simpa only [hteq] using h2
    omega
  have hci_lt_hi : t < hi → ONH.leafHi ci < runLeafHi ONH X hi := by
    intro hlt
    have h1 := (runLeaf_spec ONH hXI (show t + 1 ≤ hi by omega) hhi).1
    have hlo_next : ONH.leafHi ci = runLeafLo ONH X (t + 1) := by
      simp only [runLeafLo, show t + 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
      exact hcc.2.2 t (by omega)
    omega
  let cuts1 : Finset ℕ := if lo < t then insert (ONH.leafLo ci) cuts else cuts
  let cuts2 : Finset ℕ := if t < hi then insert (ONH.leafHi ci) cuts1 else cuts1
  have hs1 :
      ValidCuts D.N cuts1 ∧
      let sfm1 := (if hlt1 : lo < t ∧ ONH.leafLo ci < D.N then
          splitFindminSFM.split st.sfm ⟨ONH.leafLo ci, hlt1.2⟩ else Comp.pure st.sfm)
      splitFindminSFM.Valid sfm1.val (fun p => st.tent (ONH.posLeaf p)) cuts1 ∧
      sfm1.cost + splitFindminSFM.remCost sfm1.val ≤ splitFindminSFM.remCost st.sfm ∧
      ExactInterval D.N cuts1 (ONH.leafLo ci) (runLeafHi ONH X hi) ∧
      (lo < t → ExactInterval D.N cuts1 (runLeafLo ONH X lo) (ONH.leafLo ci)) ∧
      (∀ c ∈ cuts1, c ∈ cuts ∨ (runLeafLo ONH X lo < c ∧ c < runLeafHi ONH X hi)) ∧
      cuts ⊆ cuts1 := by
    by_cases hlt1 : lo < t
    · have h1 := hlo_lt_ci hlt1
      have h2 : ONH.leafLo ci < runLeafHi ONH X hi := by omega
      obtain ⟨hp1, hltN, hnot1, hexL, hexR⟩ := exactInterval_split hex h1 h2
      have hcond : lo < t ∧ ONH.leafLo ci < D.N := ⟨hlt1, hltN⟩
      simp only [cuts1, hlt1, ↓reduceIte, hcond, ↓reduceDIte]
      refine ⟨validCuts_insert hinv.vc hp1 hltN,
        splitFindminSFM.split_valid st.sfm _ cuts ⟨ONH.leafLo ci, hltN⟩ hinv.vc hinv.sfm_valid hp1 hnot1,
        splitFindminSFM.split_cost st.sfm _ cuts ⟨ONH.leafLo ci, hltN⟩ hinv.vc hinv.sfm_valid hp1 hnot1,
        hexR, fun _ => hexL, ?_, Finset.subset_insert _ _⟩
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hm
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl hm
    · have heq : lo = t := by omega
      have hlo_eq : runLeafLo ONH X lo = ONH.leafLo ci := by subst heq; simp [runLeafLo, ht, ci]
      simp only [cuts1, hlt1, ↓reduceIte, false_and, ↓reduceDIte, Comp.pure_val, Comp.pure_cost, zero_add]
      exact ⟨hinv.vc, hinv.sfm_valid, le_refl _, hlo_eq ▸ hex, fun h => False.elim h,
        fun _ hc => Or.inl hc, Finset.Subset.refl _⟩
  set sfm1C := if hlt1 : lo < t ∧ ONH.leafLo ci < D.N then
    splitFindminSFM.split st.sfm ⟨ONH.leafLo ci, hlt1.2⟩ else Comp.pure st.sfm
  have hs2 :
      ValidCuts D.N cuts2 ∧
      let sfm2 := (if hlt2 : t < hi ∧ ONH.leafHi ci < D.N then
          splitFindminSFM.split sfm1C.val ⟨ONH.leafHi ci, hlt2.2⟩ else Comp.pure sfm1C.val)
      splitFindminSFM.Valid sfm2.val (fun p => st.tent (ONH.posLeaf p)) cuts2 ∧
      sfm2.cost + splitFindminSFM.remCost sfm2.val ≤ splitFindminSFM.remCost sfm1C.val ∧
      ExactInterval D.N cuts2 (ONH.leafLo ci) (ONH.leafHi ci) ∧
      (lo < t → ExactInterval D.N cuts2 (runLeafLo ONH X lo) (ONH.leafLo ci)) ∧
      (t < hi → ExactInterval D.N cuts2 (ONH.leafHi ci) (runLeafHi ONH X hi)) ∧
      (∀ c ∈ cuts2, c ∈ cuts ∨ (runLeafLo ONH X lo < c ∧ c < runLeafHi ONH X hi)) ∧
      cuts ⊆ cuts2 := by
    by_cases hlt2 : t < hi
    · have h2 := hci_lt_hi hlt2
      obtain ⟨hp2, hltN2, hnot2, hexM, hexR⟩ := exactInterval_split hs1.2.2.2.1 hb_ci.1 h2
      have hcond : t < hi ∧ ONH.leafHi ci < D.N := ⟨hlt2, hltN2⟩
      simp only [cuts2, hlt2, ↓reduceIte, hcond, ↓reduceDIte]
      refine ⟨validCuts_insert hs1.1 hp2 hltN2,
        splitFindminSFM.split_valid sfm1C.val _ cuts1 ⟨ONH.leafHi ci, hltN2⟩ hs1.1 hs1.2.1 hp2 hnot2,
        splitFindminSFM.split_cost sfm1C.val _ cuts1 ⟨ONH.leafHi ci, hltN2⟩ hs1.1 hs1.2.1 hp2 hnot2,
        hexM, fun hlt1 => exactInterval_insert_disjoint (hs1.2.2.2.2.1 hlt1) (Or.inr (le_of_lt hb_ci.1)),
        fun _ => hexR, ?_, Finset.Subset.trans hs1.2.2.2.2.2.2 (Finset.subset_insert _ _)⟩
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hm
      · exact Or.inr ⟨by omega, h2⟩
      · exact hs1.2.2.2.2.2.1 c hm
    · have heq : hi = t := by omega
      have hhi_eq : runLeafHi ONH X hi = ONH.leafHi ci := by subst heq; simp [runLeafHi, ht, ci]
      simp only [cuts2, hlt2, ↓reduceIte, false_and, ↓reduceDIte, Comp.pure_val, Comp.pure_cost, zero_add]
      exact ⟨hs1.1, hs1.2.1, le_refl _, hhi_eq ▸ hs1.2.2.2.1, hs1.2.2.2.2.1,
        fun h => False.elim h, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2⟩
  set sfm2C := if hlt2 : t < hi ∧ ONH.leafHi ci < D.N then
    splitFindminSFM.split sfm1C.val ⟨ONH.leafHi ci, hlt2.2⟩ else Comp.pure sfm1C.val
  have hdisj_keep : ∀ l r, ExactInterval D.N cuts l r →
      (r ≤ runLeafLo ONH X lo ∨ runLeafHi ONH X hi ≤ l) → ExactInterval D.N cuts2 l r := by
    intro l r hex0 hdisj
    refine ⟨hex0.1, hex0.2.1, ?_, ?_, ?_⟩
    · rcases hex0.2.2.1 with h0 | hm; exact Or.inl h0; exact Or.inr (hs2.2.2.2.2.2.2.2 hm)
    · rcases hex0.2.2.2.1 with hN | hm; exact Or.inl hN; exact Or.inr (hs2.2.2.2.2.2.2.2 hm)
    · intro c hc ⟨hc1, hc2⟩
      rcases hs2.2.2.2.2.2.2.1 c hc with hm | ⟨_, _⟩
      · exact hex0.2.2.2.2 c hm ⟨hc1, hc2⟩
      · omega
  -- `[runLeafLo X lo, runLeafHi X hi)` lies inside `[leafLo X, leafHi X)`!
  have hrun_in_X : ONH.leafLo X ≤ runLeafLo ONH X lo ∧ runLeafHi ONH X hi ≤ ONH.leafHi X := by
    have hr := runLeaf_spec ONH hXI hlo hhi
    have h1 : ONH.leafLo X ≤ runLeafLo ONH X lo := by
      have hlo_lt : lo < (ONH.childOrder X).length := by omega
      have hsub := leafInterval_subset_of_anc ONH (ONH.forest.isAncestor_parent ((ONH.childOrder_mem X _).mp (List.getElem_mem hlo_lt)))
      simpa [runLeafLo, hlo_lt] using hsub.1
    have h2 : runLeafHi ONH X hi ≤ ONH.leafHi X := by
      have hsub := leafInterval_subset_of_anc ONH (ONH.forest.isAncestor_parent ((ONH.childOrder_mem X _).mp (List.getElem_mem hhi)))
      simpa [runLeafHi, hhi] using hsub.2
    exact ⟨h1, h2⟩
  -- Build `st1 := { st with sfm := sfm2C.val }` and show `StructInv ONH cuts2 st1 onStack`!
  let st1 : EvalState ONH hN := { st with sfm := sfm2C.val }
  have hinv1 : StructInv ONH cuts2 st1 onStack :=
    { vc := hs2.1
      sfm_valid := hs2.2.1
      emit_iff_leaf_ret := hinv.emit_iff_leaf_ret
      emit_relaxed := hinv.emit_relaxed
      leaf_never_live := hinv.leaf_never_live
      unopened_desc := hinv.unopened_desc
      root_unopened_exact := fun r hr hru => by
        have hnot1 : ¬ ONH.forest.IsAncestor r X := fun ha => hX_not_unop (hinv.unopened_desc r X hru ha)
        have hnot2 : ¬ ONH.forest.IsAncestor X r := fun ha => by
          have hr0 : ONH.forest.depth r = 0 := ONH.forest.depth_root r ((ONH.rootOrder_mem r).mp hr)
          have hdx : ONH.forest.depth X = 0 := by have := ha.1; omega
          have heq : X = r := by have := ha.2; rw [hdx, ← hr0, ONH.forest.ancestorAt_depth] at this; exact this.symm
          exact hnot1 (heq ▸ ONH.forest.isAncestor_refl r)
        have hd := leafInterval_disjoint_of_incomparable ONH hnot1 hnot2
        exact hdisj_keep _ _ (hinv.root_unopened_exact r hr hru) (by omega)
      live_valid := fun Y sl ex ps hnot hsY => by
        have ⟨hYI, hpv⟩ := hinv.live_valid Y sl ex ps hnot hsY
        have hnot_ancY : ¬ ONH.forest.IsAncestor Y X := fun ha => hnot (hstack_anc Y ha)
        have hY_disj_run : ONH.leafHi Y ≤ runLeafLo ONH X lo ∨ runLeafHi ONH X hi ≤ ONH.leafLo Y := by
          by_cases hXY : ONH.forest.IsAncestor X Y
          · -- `Y` is a strict descendant of `X`, hence descendant of some child `cY` of `X`!
            have hne : Y ≠ X := fun h => hnot_ancY (h ▸ ONH.forest.isAncestor_refl X)
            have hlt_d : ONH.forest.depth X < ONH.forest.depth Y := by
              rcases lt_or_eq_of_le hXY.1 with h | h
              · exact h
              · exfalso; apply hne; have := hXY.2; rw [h, ONH.forest.ancestorAt_depth] at this; exact this
            set cY := ONH.forest.ancestorAt Y (ONH.forest.depth X + 1)
            have hdcY : ONH.forest.depth cY = ONH.forest.depth X + 1 :=
              ONH.forest.depth_ancestorAt (by omega : ONH.forest.depth X + 1 ≤ ONH.forest.depth Y)
            have hacY := ONH.forest.isAncestor_ancestorAt (by omega : ONH.forest.depth X + 1 ≤ ONH.forest.depth Y)
            cases hpcY : ONH.forest.parent cY with
            | none => have h0 := ONH.forest.depth_root cY hpcY; omega
            | some pY =>
              have hdpY := ONH.forest.depth_parent cY pY hpcY
              have hpY_eq : pY = X := ONH.forest.isAncestor_of_eq_depth
                (ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpcY) hacY) hXY (by omega)
              rw [hpY_eq] at hpcY
              have hcY_mem : cY ∈ ONH.childOrder X := (ONH.childOrder_mem X cY).mpr hpcY
              obtain ⟨kY, hkY, hkY_eq⟩ := List.mem_iff_getElem.mp hcY_mem
              have hkY_out : kY < lo ∨ hi < kY := by
                by_contra hin; push Not at hin
                have hu := hunop kY hkY hin.1 hin.2
                rw [hkY_eq] at hu
                have hYu := hinv.unopened_desc cY Y hu hacY
                rw [hsY] at hYu; cases hYu
              have hsubY : ONH.leafLo cY ≤ ONH.leafLo Y ∧ ONH.leafHi Y ≤ ONH.leafHi cY :=
                leafInterval_subset_of_anc ONH hacY
              rcases hkY_out with hlt_lo | hgt_hi
              · left
                -- `leafHi cY ≤ runLeafLo X lo` since `kY < lo`!
                have hhi_prev : runLeafHi ONH X (lo - 1) = runLeafLo ONH X lo := by
                  simp only [runLeafHi, runLeafLo, show lo - 1 < (ONH.childOrder X).length by omega,
                    show lo < (ONH.childOrder X).length by omega, ↓reduceDIte]
                  have h2 := hcc.2.2 (lo - 1) (by omega)
                  have heq : lo - 1 + 1 = lo := by omega
                  simpa only [heq] using h2
                have hcY_le : ONH.leafHi cY ≤ runLeafHi ONH X (lo - 1) := by
                  by_cases heqk : kY = lo - 1
                  · simp only [runLeafHi, show lo - 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
                    rw [← hkY_eq]; simp only [heqk, le_refl]
                  · have h2 := (runLeaf_spec ONH hXI (show kY + 1 ≤ lo - 1 by omega) (by omega)).1
                    have hmid : ONH.leafHi cY = runLeafLo ONH X (kY + 1) := by
                      rw [← hkY_eq]; simp only [runLeafLo, show kY + 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
                      exact hcc.2.2 kY (by omega)
                    omega
                omega
              · right
                have hlo_next : runLeafHi ONH X hi = runLeafLo ONH X (hi + 1) := by
                  simp only [runLeafHi, runLeafLo, hhi, show hi + 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
                  exact hcc.2.2 hi (by omega)
                have hle_cY : runLeafLo ONH X (hi + 1) ≤ ONH.leafLo cY := by
                  by_cases heqk : hi + 1 = kY
                  · simp only [runLeafLo, show hi + 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
                    rw [← hkY_eq]; simp only [heqk, le_refl]
                  · have h2 := (runLeaf_spec ONH hXI (show hi + 1 ≤ kY - 1 by omega) (by omega)).1
                    have hmid : runLeafHi ONH X (kY - 1) = ONH.leafLo cY := by
                      rw [← hkY_eq]; simp only [runLeafHi, show kY - 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
                      have h3 := hcc.2.2 (kY - 1) (by omega)
                      have heq : kY - 1 + 1 = kY := by omega
                      simpa only [heq] using h3
                    omega
                omega
          · have hd := leafInterval_disjoint_of_incomparable ONH hnot_ancY hXY
            omega
        refine ⟨hYI, { wf := hpv.wf, ordered := hpv.ordered, cover := hpv.cover, unreg_exact := ?_, reg_exact := ?_ }⟩
        · intro lo' hi' hm
          have h0 := hpv.unreg_exact lo' hi' hm
          have hwf' := hpv.wf (.unreg lo' hi') hm
          have hsub1 : ONH.leafLo Y ≤ runLeafLo ONH Y lo' := by
            have hlo' : lo' < (ONH.childOrder Y).length := by omega
            have h := leafInterval_subset_of_anc ONH (ONH.forest.isAncestor_parent ((ONH.childOrder_mem Y _).mp (List.getElem_mem hlo')))
            simpa [runLeafLo, hlo'] using h.1
          have hsub2 : runLeafHi ONH Y hi' ≤ ONH.leafHi Y := by
            have h := leafInterval_subset_of_anc ONH (ONH.forest.isAncestor_parent ((ONH.childOrder_mem Y _).mp (List.getElem_mem hwf'.2)))
            simpa [runLeafHi, hwf'.2] using h.2
          exact ⟨hdisj_keep _ _ h0.1 (by omega), h0.2⟩
        · intro c hm hcu
          have hpc := hpv.wf (.reg c) hm
          have hsub := leafInterval_subset_of_anc ONH (ONH.forest.isAncestor_parent hpc)
          exact hdisj_keep _ _ (hpv.reg_exact c hm hcu) (by omega) }
  -- Now trace the two optional boundary decreases (`st1 → st2 → st3`)!
  let leftComp : Comp (EvalState ONH hN) :=
    if lo < t then
      Comp.bind (Comp.emit .arrayRead (aux.childArr X (t - 1))) fun ocL =>
        match ocL with
        | none => Comp.pure st1
        | some cL =>
          Comp.bind (Comp.realAdd z (ONH.S ci)) fun s1 =>
          Comp.bind (Comp.realAdd s1 (ONH.gap X (t - 1))) fun s2 =>
          Comp.bind (Comp.realMax b s2) fun uL =>
            decreaseLeaf (ONH.rep cL) (uL : WithTop ℝ) st1
    else Comp.pure st1
  have hleft :
      StructInv ONH cuts2 leftComp.val onStack ∧
      leftComp.val.emitted = st.emitted ∧
      leftComp.val.status = st.status ∧
      (∀ w, leftComp.val.tent w ≤ st.tent w) ∧
      (∀ w, ¬ (runLeafLo ONH X lo ≤ (ONH.leafPos w).val ∧ (ONH.leafPos w).val < runLeafHi ONH X hi) →
        leftComp.val.tent w = st.tent w) ∧
      (∀ w (u : ℝ), (u : WithTop ℝ) ≤ st.tent w → u ≤ b → (u : WithTop ℝ) ≤ leftComp.val.tent w) ∧
      (∀ hlt : lo < t,
        leftComp.val.tent (ONH.rep ((ONH.childOrder X)[t - 1]'(by omega))) ≤
          ((max b (z + ONH.S ci + ONH.gap X (t - 1)) : ℝ) : WithTop ℝ)) ∧
      leftComp.cost ≤ 5020 ∧
      splitFindminSFM.remCost leftComp.val.sfm ≤ splitFindminSFM.remCost st1.sfm := by
    by_cases hlt : lo < t
    · have hca := aux.childArr_spec X (t - 1) (by omega)
      set cL := (ONH.childOrder X)[t - 1]'(by omega)
      set uL : ℝ := max b (z + ONH.S ci + ONH.gap X (t - 1))
      have hdL := decreaseLeaf_spec hinv1 (ONH.rep cL) (uL : WithTop ℝ)
      have hcL_unop : st.status cL = .unopened := hunop (t - 1) (by omega) (by omega) (by omega)
      have hrep_unop : st.status (ONH.leaf (ONH.rep cL)) = .unopened :=
        hinv.unopened_desc cL _ hcL_unop (ONH.rep_below cL)
      have hrep_em : st.emitted (ONH.rep cL) = ⊤ := by
        by_contra hne
        have hret := (hinv.emit_iff_leaf_ret (ONH.rep cL)).mp hne
        rw [hrep_unop] at hret; cases hret
      have hrep_in : runLeafLo ONH X lo ≤ (ONH.leafPos (ONH.rep cL)).val ∧
          (ONH.leafPos (ONH.rep cL)).val < runLeafHi ONH X hi :=
        ((runLeaf_spec ONH hXI hlo hhi).2.2 (ONH.rep cL)).mpr
          ⟨t - 1, by omega, by omega, by omega, ONH.rep_below cL⟩
      have huL_ge_b : b ≤ uL := le_max_left _ _
      simp only [leftComp, hlt, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
        hca, Comp.realAdd_val, Comp.realAdd_cost, Comp.realMax_val, Comp.realMax_cost]
      refine ⟨hdL.1, hdL.2.1, hdL.2.2.1, hdL.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, hdL.2.2.2.2.2.2.2.2⟩
      · intro w hout
        exact hdL.2.2.2.1 w (fun h => hout (h ▸ hrep_in))
      · intro w u hu hub
        by_cases hw : w = ONH.rep cL
        · subst hw; rw [hdL.2.2.2.2.1 hrep_em]; exact le_min hu (WithTop.coe_le_coe.mpr (hub.trans huL_ge_b))
        · rw [hdL.2.2.2.1 w hw]; exact hu
      · intro _; rw [hdL.2.2.2.2.1 hrep_em]; exact min_le_right _ _
      · have hc := hdL.2.2.2.2.2.2.2.1
        change 1 + (1 + (1 + (3 + (decreaseLeaf (ONH.rep cL) (uL : WithTop ℝ) st1).cost))) ≤ 5020
        omega
    · simp only [leftComp, hlt, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      exact ⟨hinv1, rfl, rfl, fun _ => le_refl _, fun _ _ => rfl, fun _ _ hu _ => hu, fun h => False.elim h, by omega, le_refl _⟩
  set st2 := leftComp.val
  let rightComp : Comp (EvalState ONH hN) :=
    if t < hi then
      Comp.bind (Comp.emit .arrayRead (aux.childArr X (t + 1))) fun ocR =>
        match ocR with
        | none => Comp.pure st2
        | some cR =>
          Comp.bind (Comp.realAdd z (ONH.S ci)) fun s1 =>
          Comp.bind (Comp.realAdd s1 (ONH.gap X t)) fun s2 =>
          Comp.bind (Comp.realMax b s2) fun uR =>
            decreaseLeaf (ONH.rep cR) (uR : WithTop ℝ) st2
    else Comp.pure st2
  have hright :
      StructInv ONH cuts2 rightComp.val onStack ∧
      rightComp.val.emitted = st.emitted ∧
      rightComp.val.status = st.status ∧
      (∀ w, rightComp.val.tent w ≤ st2.tent w) ∧
      (∀ w, ¬ (runLeafLo ONH X lo ≤ (ONH.leafPos w).val ∧ (ONH.leafPos w).val < runLeafHi ONH X hi) →
        rightComp.val.tent w = st2.tent w) ∧
      (∀ w (u : ℝ), (u : WithTop ℝ) ≤ st2.tent w → u ≤ b → (u : WithTop ℝ) ≤ rightComp.val.tent w) ∧
      (∀ hlt : t < hi,
        rightComp.val.tent (ONH.rep ((ONH.childOrder X)[t + 1]'(by omega))) ≤
          ((max b (z + ONH.S ci + ONH.gap X t) : ℝ) : WithTop ℝ)) ∧
      rightComp.cost ≤ 5020 ∧
      splitFindminSFM.remCost rightComp.val.sfm ≤ splitFindminSFM.remCost st2.sfm := by
    by_cases hlt : t < hi
    · have hca := aux.childArr_spec X (t + 1) (by omega)
      set cR := (ONH.childOrder X)[t + 1]'(by omega)
      set uR : ℝ := max b (z + ONH.S ci + ONH.gap X t)
      have hdR := decreaseLeaf_spec hleft.1 (ONH.rep cR) (uR : WithTop ℝ)
      have hcR_unop : st.status cR = .unopened := hunop (t + 1) (by omega) (by omega) (by omega)
      have hrep_unop : st.status (ONH.leaf (ONH.rep cR)) = .unopened :=
        hinv.unopened_desc cR _ hcR_unop (ONH.rep_below cR)
      have hrep_em : st2.emitted (ONH.rep cR) = ⊤ := by
        rw [hleft.2.1]; by_contra hne
        have hret := (hinv.emit_iff_leaf_ret (ONH.rep cR)).mp hne
        rw [hrep_unop] at hret; cases hret
      have hrep_in : runLeafLo ONH X lo ≤ (ONH.leafPos (ONH.rep cR)).val ∧
          (ONH.leafPos (ONH.rep cR)).val < runLeafHi ONH X hi :=
        ((runLeaf_spec ONH hXI hlo hhi).2.2 (ONH.rep cR)).mpr
          ⟨t + 1, by omega, by omega, by omega, ONH.rep_below cR⟩
      have huR_ge_b : b ≤ uR := le_max_left _ _
      simp only [rightComp, hlt, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
        hca, Comp.realAdd_val, Comp.realAdd_cost, Comp.realMax_val, Comp.realMax_cost]
      refine ⟨hdR.1, hdR.2.1.trans hleft.2.1, hdR.2.2.1.trans hleft.2.2.1, hdR.2.2.2.2.2.2.1,
        ?_, ?_, ?_, ?_, hdR.2.2.2.2.2.2.2.2⟩
      · intro w hout
        exact hdR.2.2.2.1 w (fun h => hout (h ▸ hrep_in))
      · intro w u hu hub
        by_cases hw : w = ONH.rep cR
        · subst hw; rw [hdR.2.2.2.2.1 hrep_em]; exact le_min hu (WithTop.coe_le_coe.mpr (hub.trans huR_ge_b))
        · rw [hdR.2.2.2.1 w hw]; exact hu
      · intro _; rw [hdR.2.2.2.2.1 hrep_em]; exact min_le_right _ _
      · have hc := hdR.2.2.2.2.2.2.2.1
        change 1 + (1 + (1 + (3 + (decreaseLeaf (ONH.rep cR) (uR : WithTop ℝ) st2).cost))) ≤ 5020
        omega
    · simp only [rightComp, hlt, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      exact ⟨hleft.1, hleft.2.1, hleft.2.2.1, fun _ => le_refl _, fun _ _ => trivial, fun _ _ hu _ => hu,
        fun h => False.elim h, by omega, le_refl _⟩
  refine ⟨t, ht, cuts2, ht1, ht2, hanc_ci, hs2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2, ?_⟩
  unfold splitRunAt
  simp only [hdep_le, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
    Comp.pure_val, Comp.pure_cost, hla_eq, hidx_eq]
  have hst3_eq : (if t < hi then
      Comp.bind (Comp.emit .arrayRead (aux.childArr X (t + 1))) fun ocR =>
        match ocR with
        | none => Comp.pure st2
        | some cR =>
          Comp.bind (Comp.realAdd z (ONH.S ci)) fun s1 =>
          Comp.bind (Comp.realAdd s1 (ONH.gap X t)) fun s2 =>
          Comp.bind (Comp.realMax b s2) fun uR =>
            decreaseLeaf (ONH.rep cR) (uR : WithTop ℝ) st2
    else Comp.pure st2) = rightComp := rfl
  refine ⟨rfl, hright.1, hright.2.1, hright.2.2.1,
    fun w => (hright.2.2.2.1 w).trans (hleft.2.2.2.1 w),
    fun w hout => (hright.2.2.2.2.1 w hout).trans (hleft.2.2.2.2.1 w hout),
    fun w u hu hub => hright.2.2.2.2.2.1 w u (hleft.2.2.2.2.2.1 w u hu hub) hub,
    hs2.2.2.2.1, ?_, ?_, ?_⟩
  · intro hlt
    have hhi_prev : runLeafHi ONH X (t - 1) = ONH.leafLo ci := by
      simp only [runLeafHi, show t - 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
      have h2 := hcc.2.2 (t - 1) (by omega)
      have hteq : t - 1 + 1 = t := by omega
      simpa only [hteq] using h2
    exact ⟨hhi_prev ▸ hs2.2.2.2.2.1 hlt, (hright.2.2.2.1 _).trans (hleft.2.2.2.2.2.2.1 hlt)⟩
  · intro hlt
    have hlo_next : ONH.leafHi ci = runLeafLo ONH X (t + 1) := by
      simp only [runLeafLo, show t + 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
      exact hcc.2.2 t (by omega)
    exact ⟨hlo_next ▸ hs2.2.2.2.2.2.1 hlt, hright.2.2.2.2.2.2.1 hlt⟩
  · have hq := aux.hIdx.queryLA_cost_le (ONH.leaf xMin) (ONH.forest.depth X + 1) hdep_le
    have hκpos := treeQueryOverhead_pos
    have hc1 := hs1.2.2.1
    have hc2 := hs2.2.2.1
    have hcL := hleft.2.2.2.2.2.2.2.1
    have hrL := hleft.2.2.2.2.2.2.2.2
    have hcR := hright.2.2.2.2.2.2.2.1
    have hrR := hright.2.2.2.2.2.2.2.2
    have hst1_sfm : splitFindminSFM.remCost st1.sfm = splitFindminSFM.remCost sfm2C.val := rfl
    change (aux.hIdx.queryLA (ONH.leaf xMin) (ONH.forest.depth X + 1) hdep_le).cost +
      (1 + (1 + (1 + (sfm1C.cost + (sfm2C.cost + (leftComp.cost + (rightComp.cost + 0))))))) +
      splitFindminSFM.remCost rightComp.val.sfm ≤ _
    omega

/-- `splitRunAt` preserves `FeasInv` whenever `z` is feasible at `xMin` (`δ xMin ≤ z`)! -/
theorem splitRunAt_feas {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} (aux : EvalAux ONH) {X : Fin ONH.K} (hXI : ONH.isInternal X = true)
    {b z : ℝ} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < (ONH.childOrder X).length)
    {xMin : Fin D.N} (hx_in : runLeafLo ONH X lo ≤ (ONH.leafPos xMin).val ∧
      (ONH.leafPos xMin).val < runLeafHi ONH X hi)
    (hz_feas : targetDist phys sources (D.proj xMin) ≤ (z : WithTop ℝ))
    {st : EvalState ONH hN} (hf : FeasInv ONH sources st) :
    FeasInv ONH sources (splitRunAt aux X b z lo hi xMin st).val.2 := by
  obtain ⟨t, ht, ht1, ht2, hanc_ci⟩ := ((runLeaf_spec ONH hXI hlo hhi).2.2 xMin).mp hx_in
  set ci := (ONH.childOrder X)[t]'ht
  have hp_ci : ONH.forest.parent ci = some X := (ONH.childOrder_mem X ci).mp (List.getElem_mem ht)
  have hd_ci : ONH.forest.depth ci = ONH.forest.depth X + 1 := ONH.forest.depth_parent ci X hp_ci
  have hdep_le : ONH.forest.depth X + 1 ≤ ONH.forest.depth (ONH.leaf xMin) := by rw [← hd_ci]; exact hanc_ci.1
  have hla_eq : (aux.hIdx.queryLA (ONH.leaf xMin) (ONH.forest.depth X + 1) hdep_le).val = ci := by
    rw [TreeQueryIndex.queryLA_val]
    exact ONH.forest.isAncestor_of_eq_depth (ONH.forest.isAncestor_ancestorAt hdep_le) hanc_ci
      (by rw [ONH.forest.depth_ancestorAt hdep_le, hd_ci])
  have hidx_eq : aux.childIdx ci = t := by
    rw [aux.childIdx_spec X ci hp_ci]
    have hlt := List.idxOf_lt_length_iff.mpr (List.getElem_mem ht)
    exact (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (List.getElem_idxOf hlt)
  -- Soundness of supplemental offers: `δ(rep c_j) ≤ δ(xMin) + dist(xMin, rep ci) + dist(rep ci, rep c_j) ≤ z + S(ci) + gap`!
  have hdist_rep : phys.dist (D.proj xMin) (D.proj (ONH.rep ci)) ≤ (ONH.S ci : WithTop ℝ) :=
    ONH.phys_diam_le ci xMin (ONH.rep ci) hanc_ci (ONH.rep_below ci)
  have hsup_L : ∀ hlt : lo < t,
      let cL := (ONH.childOrder X)[t - 1]'(by omega)
      targetDist phys sources (D.proj (ONH.rep cL)) ≤
        ((max b (z + ONH.S ci + ONH.gap X (t - 1)) : ℝ) : WithTop ℝ) := by
    intro hlt cL
    have hgap := (ONH.gap_certified X (t - 1) (by omega)).2
    have hteq : t - 1 + 1 = t := by omega
    have hgap' : phys.dist (D.proj (ONH.rep ci)) (D.proj (ONH.rep cL)) ≤ (ONH.gap X (t - 1) : WithTop ℝ) := by
      simpa only [hteq, ci, cL] using hgap
    have h1 := targetDist_le_add_dist phys sources (D.proj xMin) (D.proj (ONH.rep ci))
    have h2 := targetDist_le_add_dist phys sources (D.proj (ONH.rep ci)) (D.proj (ONH.rep cL))
    refine h2.trans ((add_le_add (h1.trans (add_le_add hz_feas hdist_rep)) hgap').trans ?_)
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (le_max_right _ _)
  have hsup_R : ∀ hlt : t < hi,
      let cR := (ONH.childOrder X)[t + 1]'(by omega)
      targetDist phys sources (D.proj (ONH.rep cR)) ≤
        ((max b (z + ONH.S ci + ONH.gap X t) : ℝ) : WithTop ℝ) := by
    intro hlt cR
    have hgap := (ONH.gap_certified X t (by omega)).1
    have h1 := targetDist_le_add_dist phys sources (D.proj xMin) (D.proj (ONH.rep ci))
    have h2 := targetDist_le_add_dist phys sources (D.proj (ONH.rep ci)) (D.proj (ONH.rep cR))
    refine h2.trans ((add_le_add (h1.trans (add_le_add hz_feas hdist_rep)) hgap).trans ?_)
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (le_max_right _ _)
  -- Trace `FeasInv` directly through `splitRunAt`!
  unfold splitRunAt
  simp only [hdep_le, ↓reduceDIte, Comp.bind_val', Comp.emit_val, Comp.pure_val, hla_eq, hidx_eq]
  have hdec_f : ∀ (s : EvalState ONH hN) (y : Fin D.N) (u : ℝ),
      FeasInv ONH sources s → targetDist phys sources (D.proj y) ≤ (u : WithTop ℝ) →
      FeasInv ONH sources (decreaseLeaf y (u : WithTop ℝ) s).val := by
    intro s y u hfs hu
    unfold decreaseLeaf; simp only [Comp.bind_val', Comp.emit_val]
    cases s.emitted y with
    | coe _ => exact hfs
    | top =>
      simp only [Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
      refine ⟨fun w => ?_, hfs.emit_feas, hfs.live_expiry_feas⟩
      dsimp only
      by_cases hwy : w = y
      · subst hwy; rw [Function.update_self]; exact le_min (hfs.tent_feas w) hu
      · rw [Function.update_of_ne hwy]; exact hfs.tent_feas w
  let sfm1 := (if hlt1 : lo < t ∧ ONH.leafLo ci < D.N then
    splitFindminSFM.split st.sfm ⟨ONH.leafLo ci, hlt1.2⟩ else Comp.pure st.sfm).val
  let sfm2 := (if hlt2 : t < hi ∧ ONH.leafHi ci < D.N then
    splitFindminSFM.split sfm1 ⟨ONH.leafHi ci, hlt2.2⟩ else Comp.pure sfm1).val
  let st1 : EvalState ONH hN := { st with sfm := sfm2 }
  have hf1 : FeasInv ONH sources st1 := ⟨hf.tent_feas, hf.emit_feas, hf.live_expiry_feas⟩
  let st2 : EvalState ONH hN :=
    (if lo < t then
      Comp.bind (Comp.emit .arrayRead (aux.childArr X (t - 1))) fun ocL =>
        match ocL with
        | none => Comp.pure st1
        | some cL =>
          Comp.bind (Comp.realAdd z (ONH.S ci)) fun s1 =>
          Comp.bind (Comp.realAdd s1 (ONH.gap X (t - 1))) fun s2 =>
          Comp.bind (Comp.realMax b s2) fun uL =>
            decreaseLeaf (ONH.rep cL) (uL : WithTop ℝ) st1
     else Comp.pure st1).val
  have hf2 : FeasInv ONH sources st2 := by
    by_cases hlt : lo < t
    · simp only [st2, hlt, ↓reduceIte, Comp.bind_val', Comp.emit_val, aux.childArr_spec X (t - 1) (by omega),
        Comp.realAdd_val, Comp.realMax_val]
      exact hdec_f st1 _ _ hf1 (hsup_L hlt)
    · simp only [st2, hlt, ↓reduceIte, Comp.pure_val]; exact hf1
  change FeasInv ONH sources
    (if t < hi then
      Comp.bind (Comp.emit .arrayRead (aux.childArr X (t + 1))) fun ocR =>
        match ocR with
        | none => Comp.pure st2
        | some cR =>
          Comp.bind (Comp.realAdd z (ONH.S ci)) fun s1 =>
          Comp.bind (Comp.realAdd s1 (ONH.gap X t)) fun s2 =>
          Comp.bind (Comp.realMax b s2) fun uR =>
            decreaseLeaf (ONH.rep cR) (uR : WithTop ℝ) st2
     else Comp.pure st2).val
  by_cases hlt : t < hi
  · simp only [hlt, ↓reduceIte, Comp.bind_val', Comp.emit_val, aux.childArr_spec X (t + 1) (by omega),
      Comp.realAdd_val, Comp.realMax_val]
    exact hdec_f st2 _ _ hf2 (hsup_R hlt)
  · simp only [hlt, ↓reduceIte, Comp.pure_val]; exact hf2

/-- Spec of `initEvalState`: establishes `StructInv ONH rootCuts st0 (fun _ => False)`,
`FeasInv` (when `initOffer` is feasible), and costs `+ remCost ≤ 5010 * N * tau N`! -/
theorem initEvalState_spec {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (hN : 1 ≤ D.N)
    (initOffer : Fin D.N → WithTop ℝ) :
    ∃ cuts0 : Finset ℕ,
      let st0 := (initEvalState ONH hN initOffer).val
      StructInv ONH cuts0 st0 (fun _ => False) ∧
      st0.tent = initOffer ∧
      st0.emitted = (fun _ => ⊤) ∧
      st0.status = (fun _ => .unopened) ∧
      ((initEvalState ONH hN initOffer).cost + splitFindminSFM.remCost st0.sfm : ℝ) ≤
        5010 * (D.N : ℝ) * tau D.N := by
  -- Step 1: key array build `keys p = initOffer (ONH.posLeaf p)` in `2 * D.N` ops.
  let stepK := fun (arr : Fin D.N → WithTop ℝ) (p : Fin D.N) =>
    Comp.emitN .arrayWrite 2 (Function.update arr p (initOffer (ONH.posLeaf p)))
  have hkeys : (Comp.foldlM stepK (fun _ => ⊤) (List.finRange D.N)).val =
      (fun p => initOffer (ONH.posLeaf p)) ∧
      (Comp.foldlM stepK (fun _ => ⊤) (List.finRange D.N)).cost = 7 * D.N + 1 := by
    have hgen : ∀ (ps : List (Fin D.N)) (arr : Fin D.N → WithTop ℝ), ps.Nodup →
        (∀ p ∈ ps, (Comp.foldlM stepK arr ps).val p = initOffer (ONH.posLeaf p)) ∧
        (∀ p ∉ ps, (Comp.foldlM stepK arr ps).val p = arr p) ∧
        (Comp.foldlM stepK arr ps).cost = 7 * ps.length + 1 := by
      intro ps; induction ps with
      | nil => intro arr _; rw [Fold.nil_val]; exact ⟨(fun _ h => by cases h), fun _ _ => rfl, by simp [Comp.foldlM, Comp.bind_val', Comp.bind_cost', Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]⟩
      | cons q rest ih =>
        intro arr hnd
        obtain ⟨hq_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        have hrec := ih (Function.update arr q (initOffer (ONH.posLeaf q))) hrest_nd
        simp only [Comp.foldlM, Comp.bind_val', Comp.bind_cost', Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.length_cons]
        have hstep_val : (stepK arr q).val = Function.update arr q (initOffer (ONH.posLeaf q)) := rfl
        have hstep_cost : (stepK arr q).cost = 2 := rfl
        rw [hstep_val, hstep_cost]
        refine ⟨?_, ?_, by omega⟩
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hr
          · rw [hrec.2.1 p hq_not, Function.update_self]
          · exact hrec.1 p hr
        · intro p hp
          have hpq : p ≠ q := fun h => hp (h ▸ List.mem_cons_self ..)
          rw [hrec.2.1 p (fun h => hp (List.mem_cons_of_mem _ h)), Function.update_of_ne hpq]
    have hall := hgen (List.finRange D.N) (fun _ => ⊤) (List.nodup_finRange D.N)
    exact ⟨funext fun p => hall.1 p (List.mem_finRange p), by rw [hall.2.2, List.length_finRange]⟩
  -- Step 2: root cuts fold! Distinct roots have pairwise disjoint intervals `[leafLo r, leafHi r)` covering `[0, D.N)`!
  have hroots_disj : ∀ r1 r2 : Fin ONH.K, r1 ∈ ONH.rootOrder → r2 ∈ ONH.rootOrder → r1 ≠ r2 →
      ONH.leafHi r1 ≤ ONH.leafLo r2 ∨ ONH.leafHi r2 ≤ ONH.leafLo r1 := by
    intro r1 r2 hr1 hr2 hne
    have hnot1 : ¬ ONH.forest.IsAncestor r1 r2 := fun ha => by
      have hd2 := ONH.forest.depth_root r2 ((ONH.rootOrder_mem r2).mp hr2)
      have hd1 := ONH.forest.depth_root r1 ((ONH.rootOrder_mem r1).mp hr1)
      have heq := ha.2; rw [hd1, ← hd2, ONH.forest.ancestorAt_depth] at heq; exact hne heq.symm
    have hnot2 : ¬ ONH.forest.IsAncestor r2 r1 := fun ha => by
      have hd2 := ONH.forest.depth_root r2 ((ONH.rootOrder_mem r2).mp hr2)
      have hd1 := ONH.forest.depth_root r1 ((ONH.rootOrder_mem r1).mp hr1)
      have heq := ha.2; rw [hd2, ← hd1, ONH.forest.ancestorAt_depth] at heq; exact hne heq
    exact leafInterval_disjoint_of_incomparable ONH hnot1 hnot2
  have hroots_lo_inj : ∀ r1 r2 : Fin ONH.K, r1 ∈ ONH.rootOrder → r2 ∈ ONH.rootOrder →
      ONH.leafLo r1 = ONH.leafLo r2 → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    by_contra hne
    have h1 := (ONH.leafInterval_bounds r1).1
    have h2 := (ONH.leafInterval_bounds r2).1
    rcases hroots_disj r1 r2 hr1 hr2 hne with hd | hd <;> omega
  -- Every leaf `p < D.N` belongs to some root `r ∈ ONH.rootOrder`!
  have hpos_in_root : ∀ p : Fin D.N, ∃ r ∈ ONH.rootOrder,
      ONH.leafLo r ≤ p.val ∧ p.val < ONH.leafHi r := by
    intro p
    set x := ONH.posLeaf p
    set r := ONH.forest.ancestorAt (ONH.leaf x) 0
    have hdr : ONH.forest.depth r = 0 := ONH.forest.depth_ancestorAt (Nat.zero_le (ONH.forest.depth (ONH.leaf x)))
    have hpr : ONH.forest.parent r = none := by
      cases hp : ONH.forest.parent r with
      | none => rfl
      | some q => have := ONH.forest.depth_parent r q hp; omega
    have hrm : r ∈ ONH.rootOrder := (ONH.rootOrder_mem r).mpr hpr
    have hanc := ONH.forest.isAncestor_ancestorAt (Nat.zero_le (ONH.forest.depth (ONH.leaf x)))
    have hm := (ONH.leafInterval_mem r x).mp hanc
    have hpx : (ONH.leafPos x).val = p.val := congrArg Fin.val (ONH.leafPos_posLeaf p)
    exact ⟨r, hrm, hpx ▸ hm.1, hpx ▸ hm.2⟩
  -- Fold splitting at `ONH.leafLo r` (when `0 < ONH.leafLo r < D.N`) across any sublist of `ONH.rootOrder`:
  let stepSplit := fun (sfm : splitFindminSFM.State D.N hN) (r : Fin ONH.K) =>
    let lo := ONH.leafLo r
    if h : 0 < lo ∧ lo < D.N then
      splitFindminSFM.split sfm ⟨lo, h.2⟩
    else Comp.pure sfm
  have hsplit_fold : ∀ (rs : List (Fin ONH.K)) (cuts : Finset ℕ) (sfm : splitFindminSFM.State D.N hN),
      rs.Nodup → (∀ r ∈ rs, r ∈ ONH.rootOrder) →
      (∀ r ∈ rs, ONH.leafLo r ∉ cuts) →
      ValidCuts D.N cuts →
      splitFindminSFM.Valid sfm (fun p => initOffer (ONH.posLeaf p)) cuts →
      let cuts' := cuts ∪ (rs.filter (fun r => decide (0 < ONH.leafLo r ∧ ONH.leafLo r < D.N))).toFinset.image ONH.leafLo
      ValidCuts D.N cuts' ∧
      splitFindminSFM.Valid (Comp.foldlM stepSplit sfm rs).val (fun p => initOffer (ONH.posLeaf p)) cuts' ∧
      (Comp.foldlM stepSplit sfm rs).cost + splitFindminSFM.remCost (Comp.foldlM stepSplit sfm rs).val ≤
        splitFindminSFM.remCost sfm + 5 * rs.length + 1 := by
    intro rs
    induction rs with
    | nil =>
      intro cuts sfm _ _ _ hvc hval
      simp only [List.filter_nil, List.toFinset_nil, Finset.image_empty, Finset.union_empty,
        Comp.foldlM, Comp.bind_val', Comp.bind_cost', Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.pure_val, Comp.pure_cost, zero_add]
      exact ⟨hvc,hval,by omega⟩
    | cons r rest ih =>
      intro cuts sfm hnd hmem hnot hvc hval
      obtain ⟨hr_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hr_in : r ∈ ONH.rootOrder := hmem r (List.mem_cons_self ..)
      have hrest_in : ∀ r' ∈ rest, r' ∈ ONH.rootOrder := fun r' hm => hmem r' (List.mem_cons_of_mem _ hm)
      by_cases hcond : 0 < ONH.leafLo r ∧ ONH.leafLo r < D.N
      · have hnot_r : ONH.leafLo r ∉ cuts := hnot r (List.mem_cons_self ..)
        have hvc1 := validCuts_insert hvc hcond.1 hcond.2
        have hval1 := splitFindminSFM.split_valid sfm _ cuts ⟨ONH.leafLo r, hcond.2⟩ hvc hval hcond.1 hnot_r
        have hcost1 := splitFindminSFM.split_cost sfm _ cuts ⟨ONH.leafLo r, hcond.2⟩ hvc hval hcond.1 hnot_r
        have hnot1 : ∀ r' ∈ rest, ONH.leafLo r' ∉ insert (ONH.leafLo r) cuts := by
          intro r' hr' hm
          rcases Finset.mem_insert.mp hm with heq | hmc
          · exact hr_not ((hroots_lo_inj r' r (hrest_in r' hr') hr_in heq) ▸ hr')
          · exact hnot r' (List.mem_cons_of_mem _ hr') hmc
        have hrec := ih (insert (ONH.leafLo r) cuts) (splitFindminSFM.split sfm ⟨ONH.leafLo r, hcond.2⟩).val
          hrest_nd hrest_in hnot1 hvc1 hval1
        have hcuts_eq : insert (ONH.leafLo r) cuts ∪
            (rest.filter (fun r => decide (0 < ONH.leafLo r ∧ ONH.leafLo r < D.N))).toFinset.image ONH.leafLo =
            cuts ∪ ((r :: rest).filter (fun r => decide (0 < ONH.leafLo r ∧ ONH.leafLo r < D.N))).toFinset.image ONH.leafLo := by
          ext c; simp [hcond]
        rw [hcuts_eq] at hrec
        have hsv : (stepSplit sfm r).val = (splitFindminSFM.split sfm ⟨ONH.leafLo r, hcond.2⟩).val := by
          simp [stepSplit, hcond]
        have hsc : (stepSplit sfm r).cost = (splitFindminSFM.split sfm ⟨ONH.leafLo r, hcond.2⟩).cost := by
          simp [stepSplit, hcond]
        simp only [Comp.foldlM, Comp.bind_val', Comp.bind_cost', Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', hsv, hsc, List.length_cons]
        exact ⟨hrec.1, hrec.2.1, by have := hrec.2.2; omega⟩
      · have hrec := ih cuts sfm hrest_nd hrest_in (fun r' hr' => hnot r' (List.mem_cons_of_mem _ hr')) hvc hval
        have hcuts_eq : cuts ∪
            (rest.filter (fun r => decide (0 < ONH.leafLo r ∧ ONH.leafLo r < D.N))).toFinset.image ONH.leafLo =
            cuts ∪ ((r :: rest).filter (fun r => decide (0 < ONH.leafLo r ∧ ONH.leafLo r < D.N))).toFinset.image ONH.leafLo := by
          ext c; simp [hcond]
        rw [hcuts_eq] at hrec
        have hsv : (stepSplit sfm r).val = sfm := by simp [stepSplit, hcond]
        have hsc : (stepSplit sfm r).cost = 0 := by simp [stepSplit, hcond]
        simp only [Comp.foldlM, Comp.bind_val', Comp.bind_cost', Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', hsv, hsc, zero_add, List.length_cons]
        exact ⟨hrec.1,hrec.2.1,by have bound:=hrec.2.2;omega⟩
  set sfm0 := (splitFindminSFM.init (k := D.N) (hk := hN) (fun p => initOffer (ONH.posLeaf p))).val
  have hs0_val := splitFindminSFM.init_valid (k := D.N) (hk := hN) (fun p => initOffer (ONH.posLeaf p))
  have hs0_cost := splitFindminSFM.init_cost (k := D.N) (hk := hN) (fun p => initOffer (ONH.posLeaf p))
  have hsp := hsplit_fold ONH.rootOrder ∅ sfm0 ONH.rootOrder_nodup (fun _ h => h)
    (fun _ _ => by simp) (validCuts_empty D.N) hs0_val
  set cuts0 := ∅ ∪ (ONH.rootOrder.filter (fun r => decide (0 < ONH.leafLo r ∧ ONH.leafLo r < D.N))).toFinset.image ONH.leafLo
  -- Verify `ExactInterval D.N cuts0 (ONH.leafLo r) (ONH.leafHi r)` for every root `r ∈ ONH.rootOrder`!
  have hroot_ex : ∀ r ∈ ONH.rootOrder, ExactInterval D.N cuts0 (ONH.leafLo r) (ONH.leafHi r) := by
    intro r hr
    have hb := ONH.leafInterval_bounds r
    refine ⟨hb.1, hb.2, ?_, ?_, ?_⟩
    · by_cases h0 : ONH.leafLo r = 0
      · exact Or.inl h0
      · right
        simp only [cuts0, Finset.empty_union, Finset.mem_image, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨r, ⟨hr, by omega, by omega⟩, rfl⟩
    · by_cases hhiN : ONH.leafHi r = D.N
      · exact Or.inl hhiN
      · right
        obtain ⟨r2, hr2, h2a, h2b⟩ := hpos_in_root ⟨ONH.leafHi r, by omega⟩
        dsimp only at h2a h2b
        have hb2 := ONH.leafInterval_bounds r2
        have hne : r2 ≠ r := fun h => by subst h; omega
        have hlo2 : ONH.leafLo r2 = ONH.leafHi r := by
          rcases hroots_disj r r2 hr hr2 hne.symm with hd | hd <;> omega
        simp only [cuts0, Finset.empty_union, Finset.mem_image, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨r2, ⟨hr2, by omega, by omega⟩, hlo2⟩
    · intro c hc ⟨hc1, hc2⟩
      simp only [cuts0, Finset.empty_union, Finset.mem_image, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq] at hc
      obtain ⟨r2, ⟨hr2, _, _⟩, rfl⟩ := hc
      have hb2 := ONH.leafInterval_bounds r2
      have hne : r2 ≠ r := fun h => by subst h; omega
      rcases hroots_disj r r2 hr hr2 hne.symm with hd | hd <;> omega
  have hfold_val : (Comp.foldlM (fun arr p => Comp.emitN .arrayWrite 2 (Function.update arr p (initOffer (ONH.posLeaf p))))
      (fun _ => ⊤) (List.finRange D.N)).val = (fun p => initOffer (ONH.posLeaf p)) := hkeys.1
  have hfold_cost : (Comp.foldlM (fun arr p => Comp.emitN .arrayWrite 2 (Function.update arr p (initOffer (ONH.posLeaf p))))
      (fun _ => ⊤) (List.finRange D.N)).cost = 7 * D.N + 1 := hkeys.2
  refine ⟨cuts0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold initEvalState
    simp only [Comp.bind_val', Comp.pure_val]
    rw [hfold_val]
    exact
      { vc := hsp.1
        sfm_valid := hsp.2.1
        emit_iff_leaf_ret := fun x => by simp
        emit_relaxed := fun _ _ h => by cases h
        leaf_never_live := fun _ _ _ _ h => by cases h
        unopened_desc := fun _ _ _ _ => rfl
        root_unopened_exact := fun r hr _ => hroot_ex r hr
        live_valid := fun _ _ _ _ _ h => by cases h }
  · unfold initEvalState; simp only [Comp.bind_val', Comp.pure_val]
  · unfold initEvalState; simp only [Comp.bind_val', Comp.pure_val]
  · unfold initEvalState; simp only [Comp.bind_val', Comp.pure_val]
  · unfold initEvalState
    simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, add_zero]
    rw [hfold_val, hfold_cost]
    set cI := (splitFindminSFM.init (k := D.N) (hk := hN) (fun p => initOffer (ONH.posLeaf p))).cost
    set cS := (Comp.foldlM stepSplit sfm0 ONH.rootOrder).cost
    set rcF := splitFindminSFM.remCost (Comp.foldlM stepSplit sfm0 ONH.rootOrder).val
    have hsp_c : cS + rcF ≤ splitFindminSFM.remCost sfm0 + 5 * ONH.rootOrder.length + 1 := hsp.2.2
    have rootLength : ONH.rootOrder.length ≤ ONH.K := by
      simpa only [Fintype.card_fin] using ONH.rootOrder_nodup.length_le_card
    have hierarchySize : ONH.K ≤ 2*D.N:=ONH.K_le
    have hsfm0_rc : splitFindminSFM.remCost sfm0 =
        splitFindminSFM.remCost (splitFindminSFM.init (k := D.N) (hk := hN) (fun p => initOffer (ONH.posLeaf p))).val := rfl
    have hs0_c : cI + splitFindminSFM.remCost sfm0 ≤ D.N * splitFindminSFM.budgetPerElem D.N := by
      rw [hsfm0_rc]; exact hs0_cost
    have hnat : 7*D.N+1+(cI+cS)+rcF ≤ 17*D.N+2+D.N*splitFindminSFM.budgetPerElem D.N := by omega
    have hcast : ((7*D.N+1+(cI+cS) : ℕ) : ℝ)+(rcF : ℝ) ≤
        17*(D.N : ℝ)+2+(D.N : ℝ)*(splitFindminSFM.budgetPerElem D.N : ℝ) := by
      have cast : ((7*D.N+1+(cI+cS)+rcF : ℕ) : ℝ) ≤
          ((17*D.N+2+D.N*splitFindminSFM.budgetPerElem D.N : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at cast ⊢
      linarith only [cast]
    have budget:=sfm_budget_le hN
    push_cast at budget
    have nPositive : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
    have tauBound : 2*(D.N : ℝ) ≤ (D.N : ℝ)*tau D.N := by
      simpa only [mul_comm (D.N : ℝ) 2] using
        mul_le_mul_of_nonneg_left (tau_ge_two D.N) (Nat.cast_nonneg D.N)
    change ((7*D.N+1+(cI+cS) : ℕ) : ℝ)+(rcF : ℝ) ≤ 5010*(D.N : ℝ)*tau D.N
    nlinarith only [hcast,budget,nPositive,tauBound]

/-! ## Section 6: Unified Alignment, Structural Invariant & Amortized Potential (Lemma 4.7 & Lemma 7.7 Cost) -/

theorem isInternal_of_parent {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {c P : Fin ONH.K} (hp : ONH.forest.parent c = some P) :
    ONH.isInternal P = true := by
  rw [ONH.isInternal_iff]
  rintro ⟨x, rfl⟩
  exact ONH.leaf_is_leaf x c hp


end SSSP.Evaluation
