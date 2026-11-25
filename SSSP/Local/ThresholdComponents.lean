import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Primitives.SearchSelect
import SSSP.Local.OwnerDecomposition
import SSSP.Local.StateGraph
import SSSP.Local.EdgeScan
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Threshold Components and Joins (Section 5.3: Lemmas 5.8 and 5.9)

Formalizes:
1. Cycle deletion on directed `StateWalk`s (`toPath`), proving that `minRadialBottleneck` is
   always attained by a simple macro-free walk whenever reachable.
2. Definitions of `I_0`, `O_0`, `B_0 = max(I_0, O_0)` (minimum incoming/outgoing macro weights
   ignoring radial weights) and `I_*`, `O_*`, `theta = max(I_*, O_*)` (minimum bottleneck of
   incoming/outgoing macro access walks).
3. Block multigraphs `blockMultigraph`, block MSTs `blockMST`, and the postorder + preorder
   tree multisource bottleneck sweep (`treeBottleneckSweep`), plus `computeThresholdData` in
   `Comp` running in `O(m + N * tau N)` deterministic ops.
4. **Lemma 5.8 (`lem:supportbase`)**: `B_0 z < ⊤ ↔ theta z < ⊤`, and when finite:
   `r_z ≤ theta z`, `B_0 z ≤ theta z ≤ 3 * h * K^2 * B_0 z`, and `σ ≤ theta z ≤ 3 * h * K^2 * N^3 * σ`.
5. **Lemma 5.9 (`lem:join`)**: For every `W > 0` (both non-strict `≤ W` and strict `< W`),
   retaining block MST edges, state-to-owner-auxiliary joins at `theta`, and pivot corridor
   edges yields undirected connected components whose restrictions to states are **exact**
   strongly connected components of the directed local state graph at threshold `W`.
-/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives RadialParams

/-! ## Section 1: StateWalk Cycle Deletion and Minimum Macro-Free Bottleneck -/

section StateWalkBottleneck

variable {G : PosGraph} (P : RadialParams G)

namespace RadialParams.StateWalk

variable {P}

def support : ∀ {x y : StateVertex P}, P.StateWalk x y → List (StateVertex P)
  | _, _, .nil x => [x]
  | x, _, .cons _ _ rest => x :: rest.support

theorem head_mem_support {x y : StateVertex P} (q : P.StateWalk x y) : x ∈ q.support := by
  cases q <;> simp [support]

theorem last_mem_support : ∀ {x y : StateVertex P} (q : P.StateWalk x y), y ∈ q.support
  | _, _, .nil _ => by simp [support]
  | _, _, .cons _ _ rest => List.mem_cons_of_mem _ rest.last_mem_support

theorem support_length : ∀ {x y : StateVertex P} (q : P.StateWalk x y), q.support.length = q.edges + 1
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [support, edges, rest.support_length]

def suffixFrom : ∀ {x y : StateVertex P} (q : P.StateWalk x y) (z : StateVertex P),
    z ∈ q.support → P.StateWalk z y
  | x, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz; subst hz; exact .nil z
  | x, _, .cons k h rest, z, hz =>
    if hzx : z = x then hzx ▸ .cons k h rest
    else rest.suffixFrom z ((List.mem_cons.mp hz).resolve_left hzx)

theorem suffixFrom_nodup : ∀ {x y : StateVertex P} (q : P.StateWalk x y) (z : StateVertex P)
    (hz : z ∈ q.support), q.support.Nodup → (q.suffixFrom z hz).support.Nodup
  | x, _, .nil _, z, hz, hn => by
    simp only [support, List.mem_singleton] at hz; subst hz; exact hn
  | x, _, .cons _ _ rest, z, hz, hn => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact hn
    · exact rest.suffixFrom_nodup z _ (List.nodup_cons.mp hn).2

theorem suffixFrom_maxArcLen_le : ∀ {x y : StateVertex P} (q : P.StateWalk x y) (z : StateVertex P)
    (hz : z ∈ q.support), (q.suffixFrom z hz).maxArcLen ≤ q.maxArcLen
  | x, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz; subst hz; exact le_refl 0
  | x, _, .cons _ _ rest, z, hz => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · exact le_trans (rest.suffixFrom_maxArcLen_le z _) (le_max_right _ _)

theorem suffixFrom_isMacroFree : ∀ {x y : StateVertex P} (q : P.StateWalk x y) (z : StateVertex P)
    (hz : z ∈ q.support), q.isMacroFree → (q.suffixFrom z hz).isMacroFree
  | x, _, .nil _, z, hz, _ => by
    simp only [support, List.mem_singleton] at hz; subst hz; trivial
  | x, _, .cons _ _ rest, z, hz, hmf => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact hmf
    · exact rest.suffixFrom_isMacroFree z _ hmf.2

/-- Cycle deletion on directed state walks, preserving macro-freeness and never increasing `maxArcLen`. -/
def toPath : ∀ {x y : StateVertex P} (q : P.StateWalk x y),
    { r : P.StateWalk x y // r.support.Nodup ∧ r.maxArcLen ≤ q.maxArcLen ∧
      (q.isMacroFree → r.isMacroFree) }
  | _, _, .nil x => ⟨.nil x, List.nodup_singleton x, le_refl 0, fun _ => trivial⟩
  | x, _, .cons k h rest =>
    let ⟨r, hnd, hmax, hmf⟩ := rest.toPath
    if hx : x ∈ r.support then
      ⟨r.suffixFrom x hx,
       r.suffixFrom_nodup x hx hnd,
       le_trans (r.suffixFrom_maxArcLen_le x hx) (le_trans hmax (le_max_right _ _)),
       fun hq => r.suffixFrom_isMacroFree x hx (hmf hq.2)⟩
    else
      ⟨.cons k h r,
       List.nodup_cons.mpr ⟨hx, hnd⟩,
       max_le_max_left (P.arcLen k) hmax,
       fun hq => ⟨hq.1, hmf hq.2⟩⟩

def arcList : ∀ {x y : StateVertex P}, P.StateWalk x y → List (ArcKind G.m)
  | _, _, .nil _ => []
  | _, _, .cons k _ rest => k :: rest.arcList

theorem arcList_length : ∀ {x y : StateVertex P} (q : P.StateWalk x y), q.arcList.length = q.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [arcList, edges, rest.arcList_length]

theorem maxArcLen_eq_foldl : ∀ {x y : StateVertex P} (q : P.StateWalk x y),
    q.maxArcLen = q.arcList.foldr (fun k acc => max (P.arcLen k) acc) 0
  | _, _, .nil _ => rfl
  | _, _, .cons k _ rest => by simp [maxArcLen, arcList, rest.maxArcLen_eq_foldl]

theorem nodup_edges_lt {x y : StateVertex P} (q : P.StateWalk x y) (hnd : q.support.Nodup) :
    q.edges < Fintype.card (StateVertex P) := by
  have h1 := hnd.length_le_card
  rw [q.support_length] at h1
  omega

end RadialParams.StateWalk

/-- Macro-free directed reachability in the radial state graph. -/
def MacroFreeReachable (x y : StateVertex P) : Prop :=
  ∃ q : P.StateWalk x y, q.isMacroFree

/-- Finite set of all `ArcKind G.m` values (since `Fin G.m` is finite). -/
noncomputable def allArcKinds (m : ℕ) : Finset (ArcKind m) := by
  classical
  exact insert .phaseSwitch
    ((Finset.univ : Finset (Fin m)).biUnion fun e =>
      {.intrastate e, .nearTransfer e, .farTransfer e, .pivotRadial e, .macroReset e})

theorem mem_allArcKinds {m : ℕ} (k : ArcKind m) : k ∈ allArcKinds m := by
  classical
  cases k <;> simp [allArcKinds]

/-- Every macro-free reachable pair `(x, y)` admits a minimum-bottleneck macro-free state walk! -/
theorem exists_min_macroFree_walk {x y : StateVertex P} (hr : MacroFreeReachable P x y) :
    ∃ q : P.StateWalk x y, q.isMacroFree ∧
      ∀ r : P.StateWalk x y, r.isMacroFree → q.maxArcLen ≤ r.maxArcLen := by
  classical
  let Kset := allArcKinds G.m
  let N := Fintype.card (StateVertex P)
  let validLists : Finset (List (ArcKind G.m)) :=
    (Finset.range N).biUnion fun len =>
      (Fintype.piFinset fun _ : Fin len => Kset).image fun f => List.ofFn f
  let realized : Finset (List (ArcKind G.m)) :=
    validLists.filter fun l => ∃ q : P.StateWalk x y, q.isMacroFree ∧ q.arcList = l
  have hmem_valid : ∀ (r : P.StateWalk x y), r.support.Nodup → r.isMacroFree → r.arcList ∈ realized := by
    intro r hnd hmf
    have hlt : r.arcList.length < N := by rw [r.arcList_length]; exact r.nodup_edges_lt hnd
    refine Finset.mem_filter.mpr ⟨?_, ⟨r, hmf, rfl⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨r.arcList.length, Finset.mem_range.mpr hlt, ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin r.arcList.length => r.arcList[i], by simp [Kset, mem_allArcKinds], List.ofFn_getElem⟩
  have hne : realized.Nonempty := by
    obtain ⟨q0, hmf0⟩ := hr
    let ⟨q', hnd, _, hmf'⟩ := q0.toPath
    exact ⟨q'.arcList, hmem_valid q' hnd (hmf' hmf0)⟩
  let bottleneck : List (ArcKind G.m) → ℝ := fun l => l.foldr (fun k acc => max (P.arcLen k) acc) 0
  obtain ⟨lmin, hlmin, hmin⟩ := realized.exists_min_image bottleneck hne
  obtain ⟨_, q, hqmf, hql⟩ := Finset.mem_filter.mp hlmin
  refine ⟨q, hqmf, fun r hrmf => ?_⟩
  let ⟨r', hnd, hmax_le, hmf'⟩ := r.toPath
  have hr_mem : r'.arcList ∈ realized := hmem_valid r' hnd (hmf' hrmf)
  calc q.maxArcLen = bottleneck lmin := by rw [q.maxArcLen_eq_foldl, hql]
    _ ≤ bottleneck r'.arcList := hmin r'.arcList hr_mem
    _ = r'.maxArcLen := r'.maxArcLen_eq_foldl.symm
    _ ≤ r.maxArcLen := hmax_le

/-- Minimum bottleneck among all macro-free directed walks from `x` to `y` (`⊤` if unreachable). -/
noncomputable def minRadialBottleneck (x y : StateVertex P) : WithTop ℝ := by
  classical
  exact if h : MacroFreeReachable P x y then
    ((exists_min_macroFree_walk P h).choose.maxArcLen : WithTop ℝ)
  else ⊤

theorem minRadialBottleneck_lt_top_iff (x y : StateVertex P) :
    minRadialBottleneck P x y < ⊤ ↔ MacroFreeReachable P x y := by
  classical
  unfold minRadialBottleneck
  split_ifs with h
  · simp [h]
  · simp [h]

theorem minRadialBottleneck_le_walk {x y : StateVertex P} (q : P.StateWalk x y)
    (hmf : q.isMacroFree) :
    minRadialBottleneck P x y ≤ (q.maxArcLen : WithTop ℝ) := by
  classical
  have hr : MacroFreeReachable P x y := ⟨q, hmf⟩
  unfold minRadialBottleneck
  simp only [hr, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr ((exists_min_macroFree_walk P hr).choose_spec.2 q hmf)

theorem minRadialBottleneck_attained {x y : StateVertex P} {d : ℝ}
    (hd : minRadialBottleneck P x y = (d : WithTop ℝ)) :
    ∃ q : P.StateWalk x y, q.isMacroFree ∧ q.maxArcLen = d := by
  classical
  unfold minRadialBottleneck at hd
  split_ifs at hd with h
  · have heq := WithTop.coe_injective hd
    exact ⟨(exists_min_macroFree_walk P h).choose, (exists_min_macroFree_walk P h).choose_spec.1, heq⟩
  · cases hd

/-! ## Section 2: `I_0`, `O_0`, `B_0`, `I_*`, `O_*`, and `theta` -/

/-- `h` is an endpoint of macro edge `e` (so `e` resets into `inNativeState h` and can be
traversed from any copy of `h`). -/
def IsMacroEndpoint (e : Fin G.m) (h : Fin G.n) : Prop :=
  P.isMacro e = true ∧ (G.u e = h ∨ G.v e = h)

/-- Incoming macro reset pairs `(e, h)` reaching state `z` via a macro-free walk. -/
noncomputable def inMacroPairs (z : StateVertex P) : Finset (Fin G.m × Fin G.n) := by
  classical
  exact Finset.univ.filter fun p =>
    IsMacroEndpoint P p.1 p.2 ∧ MacroFreeReachable P (P.inNativeState p.2) z

/-- Outgoing macro tail pairs `(e, y)` reachable from state `z` via a macro-free walk. -/
noncomputable def outMacroPairs (z : StateVertex P) : Finset (Fin G.m × StateVertex P) := by
  classical
  exact Finset.univ.filter fun p =>
    IsMacroEndpoint P p.1 (P.statePhys p.2) ∧ MacroFreeReachable P z p.2

/-- `I_0(z)`: least weight of a macro edge whose head reset reaches `z` via radial arcs/switches. -/
noncomputable def I_0 (z : StateVertex P) : WithTop ℝ := by
  classical
  exact if h : (inMacroPairs P z).Nonempty then
    (((inMacroPairs P z).image fun p => G.w p.1).min' (h.image _) : WithTop ℝ)
  else ⊤

/-- `O_0(z)`: least weight of a macro edge reachable from `z` via radial arcs/switches. -/
noncomputable def O_0 (z : StateVertex P) : WithTop ℝ := by
  classical
  exact if h : (outMacroPairs P z).Nonempty then
    (((outMacroPairs P z).image fun p => G.w p.1).min' (h.image _) : WithTop ℝ)
  else ⊤

/-- `B_0(z) = max(I_0(z), O_0(z))`. -/
noncomputable def B_0 (z : StateVertex P) : WithTop ℝ := max (I_0 P z) (O_0 P z)

/-- `I_*(z)`: minimum bottleneck of an incoming macro edge + macro-free radial walk to `z`. -/
noncomputable def I_star (z : StateVertex P) : WithTop ℝ := by
  classical
  exact (inMacroPairs P z).inf fun p =>
    max (G.w p.1 : WithTop ℝ) (minRadialBottleneck P (P.inNativeState p.2) z)

/-- `O_*(z)`: minimum bottleneck of a macro-free radial walk from `z` + outgoing macro edge. -/
noncomputable def O_star (z : StateVertex P) : WithTop ℝ := by
  classical
  exact (outMacroPairs P z).inf fun p =>
    max (G.w p.1 : WithTop ℝ) (minRadialBottleneck P z p.2)

/-- `θ(z) = max(I_*(z), O_*(z))`. -/
noncomputable def theta (z : StateVertex P) : WithTop ℝ := max (I_star P z) (O_star P z)

theorem I_0_lt_top_iff (z : StateVertex P) : I_0 P z < ⊤ ↔ (inMacroPairs P z).Nonempty := by
  classical
  unfold I_0; split_ifs with h <;> simp [h]

theorem O_0_lt_top_iff (z : StateVertex P) : O_0 P z < ⊤ ↔ (outMacroPairs P z).Nonempty := by
  classical
  unfold O_0; split_ifs with h <;> simp [h]

theorem I_0_attained {z : StateVertex P} {d : ℝ} (hd : I_0 P z = (d : WithTop ℝ)) :
    ∃ (e : Fin G.m) (h : Fin G.n) (q : P.StateWalk (P.inNativeState h) z),
      IsMacroEndpoint P e h ∧ q.isMacroFree ∧ G.w e = d := by
  classical
  unfold I_0 at hd
  split_ifs at hd with hne
  · have heq := WithTop.coe_injective hd
    have hmem := Finset.min'_mem ((inMacroPairs P z).image fun p => G.w p.1) (hne.image _)
    obtain ⟨⟨e, h⟩, hp, hwe⟩ := Finset.mem_image.mp hmem
    obtain ⟨hm, q, hqmf⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨e, h, q, hm, hqmf, hwe.trans heq⟩
  · cases hd

theorem O_0_attained {z : StateVertex P} {d : ℝ} (hd : O_0 P z = (d : WithTop ℝ)) :
    ∃ (e : Fin G.m) (y : StateVertex P) (q : P.StateWalk z y),
      IsMacroEndpoint P e (P.statePhys y) ∧ q.isMacroFree ∧ G.w e = d := by
  classical
  unfold O_0 at hd
  split_ifs at hd with hne
  · have heq := WithTop.coe_injective hd
    have hmem := Finset.min'_mem ((outMacroPairs P z).image fun p => G.w p.1) (hne.image _)
    obtain ⟨⟨e, y⟩, hp, hwe⟩ := Finset.mem_image.mp hmem
    obtain ⟨hm, q, hqmf⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨e, y, q, hm, hqmf, hwe.trans heq⟩
  · cases hd

theorem I_0_le_of_pair {z : StateVertex P} {e : Fin G.m} {h : Fin G.n}
    (hm : IsMacroEndpoint P e h) (hr : MacroFreeReachable P (P.inNativeState h) z) :
    I_0 P z ≤ (G.w e : WithTop ℝ) := by
  classical
  have hmem : (e, h) ∈ inMacroPairs P z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hr⟩
  have hne : (inMacroPairs P z).Nonempty := ⟨(e, h), hmem⟩
  unfold I_0; simp only [hne, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem))

theorem O_0_le_of_pair {z : StateVertex P} {e : Fin G.m} {y : StateVertex P}
    (hm : IsMacroEndpoint P e (P.statePhys y)) (hr : MacroFreeReachable P z y) :
    O_0 P z ≤ (G.w e : WithTop ℝ) := by
  classical
  have hmem : (e, y) ∈ outMacroPairs P z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hr⟩
  have hne : (outMacroPairs P z).Nonempty := ⟨(e, y), hmem⟩
  unfold O_0; simp only [hne, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem))

theorem I_star_le_of_walk {z : StateVertex P} {e : Fin G.m} {h : Fin G.n}
    (hm : IsMacroEndpoint P e h) (q : P.StateWalk (P.inNativeState h) z) (hq : q.isMacroFree) :
    I_star P z ≤ (max (G.w e) q.maxArcLen : WithTop ℝ) := by
  classical
  have hmem : (e, h) ∈ inMacroPairs P z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, q, hq⟩
  have h1 := Finset.inf_le (f := fun p : Fin G.m × Fin G.n =>
    max (G.w p.1 : WithTop ℝ) (minRadialBottleneck P (P.inNativeState p.2) z)) hmem
  have h2 := minRadialBottleneck_le_walk P q hq
  calc I_star P z ≤ max (G.w e : WithTop ℝ) (minRadialBottleneck P (P.inNativeState h) z) := h1
    _ ≤ max (G.w e : WithTop ℝ) (q.maxArcLen : WithTop ℝ) := max_le_max_left _ h2
    _ = (max (G.w e) q.maxArcLen : WithTop ℝ) := rfl

theorem O_star_le_of_walk {z : StateVertex P} {e : Fin G.m} {y : StateVertex P}
    (hm : IsMacroEndpoint P e (P.statePhys y)) (q : P.StateWalk z y) (hq : q.isMacroFree) :
    O_star P z ≤ (max (G.w e) q.maxArcLen : WithTop ℝ) := by
  classical
  have hmem : (e, y) ∈ outMacroPairs P z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, q, hq⟩
  have h1 := Finset.inf_le (f := fun p : Fin G.m × StateVertex P =>
    max (G.w p.1 : WithTop ℝ) (minRadialBottleneck P z p.2)) hmem
  have h2 := minRadialBottleneck_le_walk P q hq
  calc O_star P z ≤ max (G.w e : WithTop ℝ) (minRadialBottleneck P z y) := h1
    _ ≤ max (G.w e : WithTop ℝ) (q.maxArcLen : WithTop ℝ) := max_le_max_left _ h2
    _ = (max (G.w e) q.maxArcLen : WithTop ℝ) := rfl

/-- Helper: `Finset.inf` of a nonempty finset into a linear order `WithTop ℝ` is attained at an element. -/
private theorem finset_inf_attained {α : Type*} (S : Finset α) (f : α → WithTop ℝ) (hS : S.Nonempty) :
    ∃ a ∈ S, S.inf f = f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hinf⟩ := ih hs
      rw [Finset.inf_insert, hinf]
      rcases le_total (f a) (f b) with hle | hle
      · exact ⟨a, Finset.mem_insert_self a s, inf_eq_left.mpr hle⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, inf_eq_right.mpr hle⟩
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs0; exact ⟨a, Finset.mem_singleton_self a, by simp⟩

theorem I_star_lt_top_iff (z : StateVertex P) : I_star P z < ⊤ ↔ (inMacroPairs P z).Nonempty := by
  classical
  constructor
  · intro hlt
    by_contra hemp
    have h0 : inMacroPairs P z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    unfold I_star at hlt; rw [h0, Finset.inf_empty] at hlt; exact lt_irrefl ⊤ hlt
  · intro ⟨⟨e, h⟩, hp⟩
    obtain ⟨hm, q, hq⟩ := (Finset.mem_filter.mp hp).2
    exact lt_of_le_of_lt (I_star_le_of_walk P hm q hq) (WithTop.coe_lt_top _)

theorem O_star_lt_top_iff (z : StateVertex P) : O_star P z < ⊤ ↔ (outMacroPairs P z).Nonempty := by
  classical
  constructor
  · intro hlt
    by_contra hemp
    have h0 : outMacroPairs P z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    unfold O_star at hlt; rw [h0, Finset.inf_empty] at hlt; exact lt_irrefl ⊤ hlt
  · intro ⟨⟨e, y⟩, hp⟩
    obtain ⟨hm, q, hq⟩ := (Finset.mem_filter.mp hp).2
    exact lt_of_le_of_lt (O_star_le_of_walk P hm q hq) (WithTop.coe_lt_top _)

theorem I_star_attained {z : StateVertex P} {d : ℝ} (hd : I_star P z = (d : WithTop ℝ)) :
    ∃ (e : Fin G.m) (h : Fin G.n) (q : P.StateWalk (P.inNativeState h) z),
      IsMacroEndpoint P e h ∧ q.isMacroFree ∧ max (G.w e) q.maxArcLen = d := by
  classical
  have hlt : I_star P z < ⊤ := by rw [hd]; exact WithTop.coe_lt_top d
  have hne := (I_star_lt_top_iff P z).mp hlt
  obtain ⟨⟨e, h⟩, hp, hinf⟩ := finset_inf_attained (inMacroPairs P z)
    (fun p => max (G.w p.1 : WithTop ℝ) (minRadialBottleneck P (P.inNativeState p.2) z)) hne
  obtain ⟨hm, hr⟩ := (Finset.mem_filter.mp hp).2
  have hbt_lt : minRadialBottleneck P (P.inNativeState h) z < ⊤ :=
    (minRadialBottleneck_lt_top_iff P _ _).mpr hr
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hbt_lt)
  obtain ⟨q, hqmf, hqmax⟩ := minRadialBottleneck_attained P hb.symm
  refine ⟨e, h, q, hm, hqmf, ?_⟩
  change I_star P z = _ at hinf
  rw [hd, ← hb, ← WithTop.coe_max] at hinf
  rw [hqmax]; exact (WithTop.coe_injective hinf).symm

theorem O_star_attained {z : StateVertex P} {d : ℝ} (hd : O_star P z = (d : WithTop ℝ)) :
    ∃ (e : Fin G.m) (y : StateVertex P) (q : P.StateWalk z y),
      IsMacroEndpoint P e (P.statePhys y) ∧ q.isMacroFree ∧ max (G.w e) q.maxArcLen = d := by
  classical
  have hlt : O_star P z < ⊤ := by rw [hd]; exact WithTop.coe_lt_top d
  have hne := (O_star_lt_top_iff P z).mp hlt
  obtain ⟨⟨e, y⟩, hp, hinf⟩ := finset_inf_attained (outMacroPairs P z)
    (fun p => max (G.w p.1 : WithTop ℝ) (minRadialBottleneck P z p.2)) hne
  obtain ⟨hm, hr⟩ := (Finset.mem_filter.mp hp).2
  have hbt_lt : minRadialBottleneck P z y < ⊤ := (minRadialBottleneck_lt_top_iff P _ _).mpr hr
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hbt_lt)
  obtain ⟨q, hqmf, hqmax⟩ := minRadialBottleneck_attained P hb.symm
  refine ⟨e, y, q, hm, hqmf, ?_⟩
  change O_star P z = _ at hinf
  rw [hd, ← hb, ← WithTop.coe_max] at hinf
  rw [hqmax]; exact (WithTop.coe_injective hinf).symm

theorem I_0_le_I_star (z : StateVertex P) : I_0 P z ≤ I_star P z := by
  cases h : I_star P z with
  | top => exact le_top
  | coe d =>
    obtain ⟨e, h', q, hm, hqmf, hmax⟩ := I_star_attained P h
    calc I_0 P z ≤ (G.w e : WithTop ℝ) := I_0_le_of_pair P hm ⟨q, hqmf⟩
      _ ≤ (d : WithTop ℝ) := WithTop.coe_le_coe.mpr (hmax ▸ le_max_left _ _)

theorem O_0_le_O_star (z : StateVertex P) : O_0 P z ≤ O_star P z := by
  cases h : O_star P z with
  | top => exact le_top
  | coe d =>
    obtain ⟨e, y, q, hm, hqmf, hmax⟩ := O_star_attained P h
    calc O_0 P z ≤ (G.w e : WithTop ℝ) := O_0_le_of_pair P hm ⟨q, hqmf⟩
      _ ≤ (d : WithTop ℝ) := WithTop.coe_le_coe.mpr (hmax ▸ le_max_left _ _)

theorem B_0_lt_top_iff_theta_lt_top (z : StateVertex P) : B_0 P z < ⊤ ↔ theta P z < ⊤ := by
  unfold B_0 theta
  rw [max_lt_iff, max_lt_iff, I_0_lt_top_iff, O_0_lt_top_iff, I_star_lt_top_iff, O_star_lt_top_iff]

theorem B_0_le_theta (z : StateVertex P) : B_0 P z ≤ theta P z :=
  max_le_max (I_0_le_I_star P z) (O_0_le_O_star P z)

end StateWalkBottleneck

/-! ## Section 3: Lemma 5.8 (`lem:supportbase`) -/

section Lemma5_8

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-- Along any macro-free walk `q : x → y`, `statePot x ≤ statePot y` (i.e., equal or `LexLt`). -/
private theorem macroFree_walk_pot_le {H : PosGraph} (P : RadialParams H)
    {x y : StateVertex P} (q : P.StateWalk x y) (hmf : q.isMacroFree) :
    P.statePot x = P.statePot y ∨ LexLt (P.statePot x) (P.statePot y) := by
  induction q with
  | nil _ => exact Or.inl rfl
  | cons k h rest ih =>
    rename_i x₀ y₀ z₀
    have h1 : P.statePot x₀ = P.statePot y₀ ∨ LexLt (P.statePot x₀) (P.statePot y₀) := by
      by_cases hint : k.isIntrastate = true
      · cases k with
        | intrastate e => exact Or.inl (P.intrastate_preserves_pot h)
        | _ => simp [ArcKind.isIntrastate] at hint
      · exact Or.inr (P.macroFree_nonIntrastate_pot_lt h hmf.1 (Bool.eq_false_iff.mpr hint))
    rcases h1 with heq | hlt
    · rcases ih hmf.2 with heq2 | hlt2
      · exact Or.inl (heq.trans heq2)
      · exact Or.inr (heq ▸ hlt2)
    · rcases ih hmf.2 with heq2 | hlt2
      · exact Or.inr (heq2 ▸ hlt)
      · exact Or.inr (lexLt_trans hlt hlt2)

/-- **Lemma 5.8 (`lem:supportbase`)**:
In the local radial state representation (`N > 2 * (L N)^4`, MST `T`):
1. `B_0 z < ⊤ ↔ theta z < ⊤`.
2. Whenever `B_0 z = (b0 : ℝ)` and `theta z = (th : ℝ)`:
   - `D.r (P.statePhys z) ≤ th`,
   - `b0 ≤ th ≤ 3 * h * K^2 * b0`,
   - and there exists an attaining macro edge `e` with corridor scale `σ = D.sigma (owner (u e)) (owner (v e))`
     such that `σ ≤ th ≤ 3 * h * K^2 * N^3 * σ`. -/
theorem local_supportbase (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (z : StateVertex (localRadialParams G T D)) :
    let P := localRadialParams G T D
    (B_0 P z < ⊤ ↔ theta P z < ⊤) ∧
    (∀ (b0 th : ℝ), B_0 P z = (b0 : WithTop ℝ) → theta P z = (th : WithTop ℝ) →
      D.r (P.statePhys z) ≤ th ∧
      b0 ≤ th ∧
      th ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * b0 ∧
      ∃ e : Fin (reducedGraph G T).m, P.isMacro e = true ∧
        let σ := D.sigma (D.owner ((reducedGraph G T).u e)) (D.owner ((reducedGraph G T).v e))
        σ ≤ th ∧ th ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * (G.n : ℝ) ^ 3 * σ) := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  let P := localRadialParams G T D
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  refine ⟨B_0_lt_top_iff_theta_lt_top P z, fun b0 th hb0 hth => ?_⟩
  -- 1. `b0 ≤ th`:
  have hb0_le_th : b0 ≤ th := by
    have := B_0_le_theta P z
    rw [hb0, hth] at this
    exact WithTop.coe_le_coe.mp this
  -- 2. `D.r (P.statePhys z) ≤ th`:
  have hrz_le_th : D.r (P.statePhys z) ≤ th := by
    have hI_le : I_star P z ≤ (th : WithTop ℝ) := by
      rw [← hth]; exact le_max_left _ _
    obtain ⟨di, hdi⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI_le (WithTop.coe_lt_top th)))
    have hdi_le : di ≤ th := WithTop.coe_le_coe.mp (hdi ▸ hI_le)
    obtain ⟨e, h, q, hm, hqmf, hmax⟩ := I_star_attained P hdi.symm
    -- Endpoint `h` of macro edge `e` has `D.r h ≤ G'.w e ≤ di ≤ th` (by Lemma 5.2, since `e` is intercell):
    have hmac_e := (localIsMacro_iff G T D e).mp hm.1
    have hrh : D.r h ≤ G'.w e := by
      have hint := D.intercell_bounds hmst' (Or.inl ⟨rfl, rfl⟩) hmac_e.1
      rcases hm.2 with rfl | rfl; exact hint.1; exact hint.2.1
    -- Walk along `q`: at every step `a → b`, either `r b = r a` or `r b ≤ arcLen ≤ q.maxArcLen ≤ th`:
    have hstep_r : ∀ {x y : StateVertex P} (w : P.StateWalk x y),
        D.r (P.statePhys x) ≤ th → w.maxArcLen ≤ th → D.r (P.statePhys y) ≤ th := by
      intro x y w
      induction w with
      | nil _ => intro hx _; exact hx
      | cons k harc rest ih =>
        rename_i x₀ y₀ z₀
        intro hx₀ hmax_w
        have hk_le : P.arcLen k ≤ th := le_trans (le_max_left _ _) hmax_w
        have hr_le : rest.maxArcLen ≤ th := le_trans (le_max_right _ _) hmax_w
        apply ih _ hr_le
        by_cases hsame : D.r (P.statePhys x₀) = D.r (P.statePhys y₀)
        · rw [← hsame]; exact hx₀
        · cases k with
          | phaseSwitch => rw [harc.1] at hsame; exact absurd rfl hsame
          | intrastate f | nearTransfer f | farTransfer f | pivotRadial f | macroReset f =>
            have hst : G'.toMultigraph.EdgeStep (P.statePhys x₀) (P.statePhys y₀) f := by
              first | exact harc.2.1
            have hdiff := (D.diff_r_bounds hmst' hst hsame).2
            exact hdiff.trans hk_le
    exact hstep_r q (hrh.trans ((le_max_left _ _).trans (hmax.trans_le hdi_le)))
      ((le_max_right _ _).trans (hmax.trans_le hdi_le))
  -- 3. `th ≤ 3 * h * K^2 * b0` and attaining macro edge `e*`:
  have hI0_le : I_0 P z ≤ (b0 : WithTop ℝ) := by rw [← hb0]; exact le_max_left _ _
  have hO0_le : O_0 P z ≤ (b0 : WithTop ℝ) := by rw [← hb0]; exact le_max_right _ _
  obtain ⟨di0, hdi0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI0_le (WithTop.coe_lt_top b0)))
  obtain ⟨do0, hdo0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hO0_le (WithTop.coe_lt_top b0)))
  have hdi0_le : di0 ≤ b0 := WithTop.coe_le_coe.mp (hdi0 ▸ hI0_le)
  have hdo0_le : do0 ≤ b0 := WithTop.coe_le_coe.mp (hdo0 ▸ hO0_le)
  obtain ⟨e_in, h_in, q_in, hm_in, hmf_in, hwe_in⟩ := I_0_attained P hdi0.symm
  obtain ⟨e_out, y_out, q_out, hm_out, hmf_out, hwe_out⟩ := O_0_attained P hdo0.symm
  -- Macro endpoint radii are `≤ b0`:
  have hr_hin : D.r h_in ≤ b0 := by
    have hmac := (localIsMacro_iff G T D e_in).mp hm_in.1
    have hint := D.intercell_bounds hmst' (Or.inl ⟨rfl, rfl⟩) hmac.1
    have h1 : D.r h_in ≤ G'.w e_in := by rcases hm_in.2 with rfl | rfl; exact hint.1; exact hint.2.1
    linarith
  have hr_yout : D.r (P.statePhys y_out) ≤ b0 := by
    have hmac := (localIsMacro_iff G T D e_out).mp hm_out.1
    have hint := D.intercell_bounds hmst' (Or.inl ⟨rfl, rfl⟩) hmac.1
    have h1 : D.r (P.statePhys y_out) ≤ G'.w e_out := by
      rcases hm_out.2 with h1 | h2 <;> [rw [← h1]; rw [← h2]] <;> [exact hint.1; exact hint.2.1]
    linarith
  have hb0_pos : 0 < b0 := by
    have := G'.w_pos e_in; linarith
  -- Bound `D.r (P.statePhys x) ≤ K^2 * b0` for ANY state `x` lying between `inNativeState h_in` and `y_out`
  -- along macro-free walks `w₁ : inNativeState h_in → x` and `w₂ : x → y_out`!
  have hmid_r_le : ∀ (x : StateVertex P),
      MacroFreeReachable P (P.inNativeState h_in) x →
      MacroFreeReachable P x y_out →
      D.r (P.statePhys x) ≤ (P.K : ℝ) ^ 2 * b0 := by
    intro x ⟨w₁, hmf₁⟩ ⟨w₂, hmf₂⟩
    by_cases hx_piv : P.statePhys x ∈ P.pivots
    · have h0 : D.r (P.statePhys x) = 0 := (D.r_eq_zero_iff _).mpr hx_piv
      rw [h0]
      exact mul_nonneg (sq_nonneg _) (le_of_lt hb0_pos)
    · have hx_pos : 0 < P.coord (P.statePhys x) := (P.coord_pos_iff _).mpr hx_piv
      by_cases hxin : P.stateIsInward x = true
      · -- `x` is phase `0`! Since `pot (inNativeState h_in) ≤ pot x = (0, -bottom x)`,
        -- `inNativeState h_in` MUST also be phase `0` (so `h_in ∉ pivots`), and `bottom x ≤ bottom (inNativeState h_in)`!
        have hpot1 := macroFree_walk_pot_le P w₁ hmf₁
        unfold RadialParams.statePot at hpot1
        have hph_x : P.statePhase x = 0 := by
          unfold RadialParams.statePhase; rw [if_pos hxin, if_neg hx_piv]
        have hph_in_le : P.statePhase (P.inNativeState h_in) ≤ 0 := by
          rcases hpot1 with heq | hlt
          · have h1 : P.statePhase (P.inNativeState h_in) = P.statePhase x := congrArg Prod.fst heq
            omega
          · rcases hlt with h1 | ⟨h1, _⟩
            · dsimp only at h1; omega
            · dsimp only at h1; omega
        have hhin_notpiv : h_in ∉ P.pivots := by
          intro hp
          have h1 : P.statePhase (P.inNativeState h_in) = 1 := by
            unfold RadialParams.statePhase
            have hin1 : P.stateIsInward (P.inNativeState h_in) = true := rfl
            have hp1 : P.statePhys (P.inNativeState h_in) ∈ P.pivots := hp
            rw [if_pos hin1, if_pos hp1]
          omega
        have hhin_pos : 0 < P.coord h_in := (P.coord_pos_iff h_in).mpr hhin_notpiv
        have hbot_le : P.stateBottom x ≤ P.stateBottom (P.inNativeState h_in) := by
          have hsx : P.stateSignedBottom x = -P.stateBottom x := by
            unfold RadialParams.stateSignedBottom; rw [if_neg hx_piv, if_pos hxin]
          have hsi : P.stateSignedBottom (P.inNativeState h_in) = -P.stateBottom (P.inNativeState h_in) := by
            unfold RadialParams.stateSignedBottom
            have hin1 : P.stateIsInward (P.inNativeState h_in) = true := rfl
            have hp1 : P.statePhys (P.inNativeState h_in) ∉ P.pivots := hhin_notpiv
            rw [if_neg hp1, if_pos hin1]
          rcases hpot1 with heq | hlt
          · have h2 : P.stateSignedBottom (P.inNativeState h_in) = P.stateSignedBottom x := congrArg Prod.snd heq
            rw [hsx, hsi] at h2; linarith
          · rcases hlt with h1 | ⟨_, h2⟩
            · dsimp only at h1; omega
            · dsimp only at h2; rw [hsx, hsi] at h2; linarith
        have ⟨_, hx_lt⟩ := P.inward_state_bounds hx_pos hxin
        have ⟨hi_lo, _⟩ := P.inward_state_bounds (z := P.inNativeState h_in) hhin_pos rfl
        have hsq_nn : 0 ≤ (P.K : ℝ) ^ 2 := sq_nonneg _
        change P.coord (P.statePhys x) ≤ (P.K : ℝ) ^ 2 * b0
        have : (P.K : ℝ) ^ 2 * P.stateBottom x ≤ (P.K : ℝ) ^ 2 * P.coord h_in :=
          mul_le_mul_of_nonneg_left (hbot_le.trans hi_lo) hsq_nn
        have : (P.K : ℝ) ^ 2 * P.coord h_in ≤ (P.K : ℝ) ^ 2 * b0 :=
          mul_le_mul_of_nonneg_left hr_hin hsq_nn
        linarith
      · -- `x` is phase `3` (positive outward)! Since `(3, +bottom x) ≤ pot y_out`,
        -- `y_out` MUST also be phase `3`, and `bottom x ≤ bottom y_out ≤ K * r(y_out)`!
        have hxout : P.stateIsOutward x = true := by
          cases hk : x.1.2 <;> simp [RadialParams.stateIsInward, RadialParams.stateIsOutward,
            CopyKind.isInward, CopyKind.isOutward, hk] at hxin ⊢
        have hpot2 := macroFree_walk_pot_le P w₂ hmf₂
        unfold RadialParams.statePot at hpot2
        have hph_x : P.statePhase x = 3 := by
          unfold RadialParams.statePhase; rw [if_neg hxin, if_neg hx_piv]
        have hph_out_ge : 3 ≤ P.statePhase y_out := by
          rcases hpot2 with heq | hlt
          · have h1 : P.statePhase x = P.statePhase y_out := congrArg Prod.fst heq; omega
          · rcases hlt with h1 | ⟨h1, _⟩
            · dsimp only at h1; omega
            · dsimp only at h1; omega
        have hy_out_phase : P.stateIsInward y_out = false ∧ P.statePhys y_out ∉ P.pivots := by
          classical
          unfold RadialParams.statePhase at hph_out_ge
          split_ifs at hph_out_ge with h1 h2 h3 <;> try omega
          exact ⟨Bool.eq_false_iff.mpr h1, h3⟩
        have hy_out_out : P.stateIsOutward y_out = true := by
          cases hk : y_out.1.2 <;> simp [RadialParams.stateIsInward, RadialParams.stateIsOutward,
            CopyKind.isInward, CopyKind.isOutward, hk] at hy_out_phase ⊢
        have hy_pos : 0 < P.coord (P.statePhys y_out) := (P.coord_pos_iff _).mpr hy_out_phase.2
        have hbot_le : P.stateBottom x ≤ P.stateBottom y_out := by
          have hsx : P.stateSignedBottom x = P.stateBottom x := by
            unfold RadialParams.stateSignedBottom; rw [if_neg hx_piv, if_neg hxin]
          have hsy : P.stateSignedBottom y_out = P.stateBottom y_out := by
            unfold RadialParams.stateSignedBottom
            rw [if_neg hy_out_phase.2, if_neg (by rw [hy_out_phase.1]; exact Bool.false_ne_true)]
          rcases hpot2 with heq | hlt
          · have h2 : P.stateSignedBottom x = P.stateSignedBottom y_out := congrArg Prod.snd heq
            rw [hsx, hsy] at h2; linarith
          · rcases hlt with h1 | ⟨_, h2⟩
            · exfalso
              have hle3 : P.statePhase y_out ≤ 3 := by
                classical unfold RadialParams.statePhase; split_ifs <;> omega
              dsimp only at h1; omega
            · dsimp only at h2; rw [hsx, hsy] at h2; linarith
        have ⟨_, hx_lt⟩ := P.outward_state_bounds hx_pos hxout
        have ⟨hy_lo, _⟩ := P.outward_state_bounds hy_pos hy_out_out
        have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
        change P.coord (P.statePhys x) ≤ (P.K : ℝ) ^ 2 * b0
        have h1 : (P.K : ℝ) * P.stateBottom x ≤ (P.K : ℝ) * ((P.K : ℝ) * P.coord (P.statePhys y_out)) :=
          mul_le_mul_of_nonneg_left (hbot_le.trans hy_lo) (le_of_lt hKpos)
        have h2 : (P.K : ℝ) * ((P.K : ℝ) * P.coord (P.statePhys y_out)) = (P.K : ℝ) ^ 2 * D.r (P.statePhys y_out) := by
          calc (P.K : ℝ) * ((P.K : ℝ) * P.coord (P.statePhys y_out))
              = (P.K : ℝ) ^ 2 * P.coord (P.statePhys y_out) := by rw [sq]; ring
            _ = (P.K : ℝ) ^ 2 * D.r (P.statePhys y_out) := rfl
        have h3 : (P.K : ℝ) ^ 2 * D.r (P.statePhys y_out) ≤ (P.K : ℝ) ^ 2 * b0 :=
          mul_le_mul_of_nonneg_left hr_yout (sq_nonneg _)
        linarith
  -- Every arc along `q_in` and `q_out` has length `≤ 3 * h * K^2 * b0`:
  have hwalk_max_le : ∀ {x y : StateVertex P} (w : P.StateWalk x y), w.isMacroFree →
      MacroFreeReachable P (P.inNativeState h_in) x →
      MacroFreeReachable P y y_out →
      w.maxArcLen ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * b0 := by
    intro x y w
    induction w with
    | nil _ =>
      intro _ _ _; simp only [RadialParams.StateWalk.maxArcLen]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) (le_of_lt hb0_pos)
    | cons k harc rest ih =>
      rename_i x₀ y₀ z₀
      intro ⟨hnm, hrmf⟩ hx₀_r hz₀_r
      have hy₀_r : MacroFreeReachable P (P.inNativeState h_in) y₀ := by
        obtain ⟨p, hpmf⟩ := hx₀_r
        exact ⟨p.append (.cons k harc (.nil y₀)),
          (RadialParams.StateWalk.isMacroFree_append _ _).mpr ⟨hpmf, hnm, trivial⟩⟩
      have hx₀_out : MacroFreeReachable P x₀ y_out := by
        obtain ⟨p, hpmf⟩ := hz₀_r
        exact ⟨.cons k harc (rest.append p),
          ⟨hnm, (RadialParams.StateWalk.isMacroFree_append _ _).mpr ⟨hrmf, hpmf⟩⟩⟩
      have hy₀_out : MacroFreeReachable P y₀ y_out := by
        obtain ⟨p, hpmf⟩ := hz₀_r
        exact ⟨rest.append p, (RadialParams.StateWalk.isMacroFree_append _ _).mpr ⟨hrmf, hpmf⟩⟩
      have hrest := ih hrmf hy₀_r hz₀_r
      apply max_le _ hrest
      have hrx₀ := hmid_r_le x₀ hx₀_r hx₀_out
      have hry₀ := hmid_r_le y₀ hy₀_r hy₀_out
      cases k with
      | phaseSwitch =>
        simp only [RadialParams.arcLen]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)) (le_of_lt hb0_pos)
      | macroReset e => simp [ArcKind.isMacro] at hnm
      | intrastate e =>
        have hrad_e : localIsMacro G T D e = false := ((P.isNearRadial_iff e).mp harc.1).1
        have hle := local_radial_edge_le G T hN D harc.2.1 hrad_e
        exact hle.trans (by
          have : max (D.r (P.statePhys x₀)) (D.r (P.statePhys y₀)) ≤ (P.K : ℝ) ^ 2 * b0 :=
            max_le hrx₀ hry₀
          have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
          nlinarith)
      | nearTransfer e =>
        have hrad_e : localIsMacro G T D e = false := ((P.isNearRadial_iff e).mp harc.1).1
        have hle := local_radial_edge_le G T hN D harc.2.1 hrad_e
        exact hle.trans (by
          have : max (D.r (P.statePhys x₀)) (D.r (P.statePhys y₀)) ≤ (P.K : ℝ) ^ 2 * b0 :=
            max_le hrx₀ hry₀
          have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
          nlinarith)
      | farTransfer e =>
        have hrad_e : localIsMacro G T D e = false := ((P.isFarPosRadial_iff e).mp harc.1).1
        have hle := local_radial_edge_le G T hN D harc.2.1 hrad_e
        exact hle.trans (by
          have : max (D.r (P.statePhys x₀)) (D.r (P.statePhys y₀)) ≤ (P.K : ℝ) ^ 2 * b0 :=
            max_le hrx₀ hry₀
          have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
          nlinarith)
      | pivotRadial e =>
        have hrad_e : localIsMacro G T D e = false := ((P.isPivotRadial_iff e).mp harc.1).1
        have hle := local_radial_edge_le G T hN D harc.2.1 hrad_e
        exact hle.trans (by
          have : max (D.r (P.statePhys x₀)) (D.r (P.statePhys y₀)) ≤ (P.K : ℝ) ^ 2 * b0 :=
            max_le hrx₀ hry₀
          have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
          nlinarith)
  have hqin_max := hwalk_max_le q_in hmf_in ⟨.nil _, trivial⟩ ⟨q_out, hmf_out⟩
  have hqout_max := hwalk_max_le q_out hmf_out ⟨q_in, hmf_in⟩ ⟨.nil _, trivial⟩
  have hcoeff_ge1 : (1 : ℝ) ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 := by
    have hh1 : (1 : ℝ) ≤ (D.h : ℝ) := by exact_mod_cast (by unfold OwnerDecomp.h; omega : 1 ≤ D.h)
    have hK2 : (2 : ℝ) ≤ (P.K : ℝ) := P.K_real_ge_two
    nlinarith
  have hth_le : th ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * b0 := by
    let B : ℝ := 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * b0
    have hwin : G'.w e_in ≤ B := by
      have : b0 ≤ B := by dsimp only [B]; nlinarith
      linarith
    have hwout : G'.w e_out ≤ B := by
      have : b0 ≤ B := by dsimp only [B]; nlinarith
      linarith
    have hI_le : I_star P z ≤ (B : WithTop ℝ) :=
      (I_star_le_of_walk P hm_in q_in hmf_in).trans (WithTop.coe_le_coe.mpr (max_le hwin hqin_max))
    have hO_le : O_star P z ≤ (B : WithTop ℝ) :=
      (O_star_le_of_walk P hm_out q_out hmf_out).trans (WithTop.coe_le_coe.mpr (max_le hwout hqout_max))
    have hmax : theta P z ≤ (B : WithTop ℝ) := max_le hI_le hO_le
    rw [hth] at hmax
    exact WithTop.coe_le_coe.mp hmax
  -- 4. Named corridor scale `σ` from whichever of `e_in, e_out` attains `B_0 z = b0`:
  have hb0_eq : b0 = di0 ∨ b0 = do0 := by
    unfold B_0 at hb0
    rw [← hdi0, ← hdo0, ← WithTop.coe_max] at hb0
    have := WithTop.coe_injective hb0
    rcases le_total di0 do0 with h | h
    · right; rw [max_eq_right h] at this; exact this.symm
    · left; rw [max_eq_left h] at this; exact this.symm
  obtain ⟨eStar, heStar_mac, heStar_w⟩ : ∃ eStar : Fin G'.m, P.isMacro eStar = true ∧ G'.w eStar = b0 := by
    rcases hb0_eq with rfl | rfl
    · exact ⟨e_in, hm_in.1, hwe_in⟩
    · exact ⟨e_out, hm_out.1, hwe_out⟩
  have hmacStar := (localIsMacro_iff G T D eStar).mp heStar_mac
  have hsig_le_w : D.sigma (D.owner (G'.u eStar)) (D.owner (G'.v eStar)) ≤ G'.w eStar :=
    (D.intercell_bounds hmst' (Or.inl ⟨rfl, rfl⟩) hmacStar.1).2.2
  refine ⟨hrz_le_th, hb0_le_th, hth_le, eStar, heStar_mac, ?_, ?_⟩
  · linarith
  · have h3nn : 0 ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
    calc th ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * b0 := hth_le
      _ = 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * G'.w eStar := by rw [heStar_w]
      _ ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 *
          ((G.n : ℝ) ^ 3 * D.sigma (D.owner (G'.u eStar)) (D.owner (G'.v eStar))) :=
          mul_le_mul_of_nonneg_left hmacStar.2 h3nn
      _ = 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * (G.n : ℝ) ^ 3 *
          D.sigma (D.owner (G'.u eStar)) (D.owner (G'.v eStar)) := by ring

end Lemma5_8

/-! ## Section 4: Block MSTs, Multisource Tree Bottleneck Sweep, and Lemma 5.9 (`lem:join`) -/

section BlockMSTAndJoins

variable {G : PosGraph} (P : RadialParams G)

/-- States belonging to bidirectional block `B`. -/
noncomputable def blockStates (B : Fin P.numBlocks) : Finset (StateVertex P) := by
  classical
  exact Finset.univ.filter fun z => P.blockOf z = B

theorem blockStates_nonempty (B : Fin P.numBlocks) : (blockStates P B).Nonempty := by
  classical
  let q := P.blockEquiv.symm B
  obtain ⟨z, hz⟩ := Quotient.exists_rep q
  refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩
  unfold RadialParams.blockOf
  rw [hz, Equiv.apply_symm_apply]

/-- Number of states in block `B` (`≥ 1`). -/
noncomputable def blockSize (B : Fin P.numBlocks) : ℕ := (blockStates P B).card

theorem blockSize_pos (B : Fin P.numBlocks) : 1 ≤ blockSize P B :=
  Finset.card_pos.mpr (blockStates_nonempty P B)

/-- Bijection between `Fin (blockSize P B)` and states in block `B`. -/
noncomputable def blockStateEquiv (B : Fin P.numBlocks) :
    Fin (blockSize P B) ≃ { z : StateVertex P // P.blockOf z = B } := by
  classical
  have hcard : Fintype.card { z : StateVertex P // P.blockOf z = B } = blockSize P B := by
    unfold blockSize blockStates; rw [Fintype.card_subtype]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Undirected intrastate edge list inside block `B`: triples `(x, y, e)` with `x, y ∈ B`
and `P.HasArc x y (.intrastate e)`. -/
noncomputable def blockEdgeList (B : Fin P.numBlocks) :
    List (Fin (blockSize P B) × Fin (blockSize P B) × Fin G.m) := by
  classical
  exact (SSSP.Outer.bucketIntrastateEdges P (SSSP.Outer.scanIntrastateEdges P) B).filterMap fun t =>
    if hx : P.blockOf t.1 = B then
      if hy : P.blockOf t.2.1 = B then
        some ((blockStateEquiv P B).symm ⟨t.1,hx⟩,
          (blockStateEquiv P B).symm ⟨t.2.1,hy⟩,t.2.2)
      else none
    else none

theorem mem_blockEdgeList (B : Fin P.numBlocks)
    (i j : Fin (blockSize P B)) (e : Fin G.m) :
    (i,j,e) ∈ blockEdgeList P B ↔
      P.HasArc (blockStateEquiv P B i).1 (blockStateEquiv P B j).1 (.intrastate e) := by
  classical
  simp only [blockEdgeList, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,y,f⟩, hm, he⟩
    split_ifs at he with hx hy
    · have hscan := ((SSSP.Outer.mem_bucketIntrastateEdges P _ B (x,y,f)).mp hm).1
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨hi,hj,hf⟩
      subst f
      have ha := (SSSP.Outer.mem_scanIntrastateEdges P x y e).mp hscan
      rw [← hi, ← hj]
      simpa only [Equiv.apply_symm_apply] using ha
    all_goals cases he
  · intro ha
    refine ⟨((blockStateEquiv P B i).1,(blockStateEquiv P B j).1,e),
      (SSSP.Outer.mem_bucketIntrastateEdges P _ B _).mpr
        ⟨(SSSP.Outer.mem_scanIntrastateEdges P _ _ e).mpr ha, (blockStateEquiv P B i).2⟩, ?_⟩
    simp only [(blockStateEquiv P B i).2, (blockStateEquiv P B j).2, ↓reduceDIte]
    change some ((blockStateEquiv P B).symm (blockStateEquiv P B i),
      (blockStateEquiv P B).symm (blockStateEquiv P B j),e) = _
    simp only [Equiv.symm_apply_apply]

/-- Undirected multigraph of bidirectional block `B`, connected by definition of `InSameBlock`. -/
noncomputable def blockMultigraph (B : Fin P.numBlocks) : Multigraph := by
  classical
  let el := blockEdgeList P B
  exact
    { n := blockSize P B
      m := el.length
      u := fun idx => (el[idx]).1
      v := fun idx => (el[idx]).2.1
      w := fun idx => G.w (el[idx]).2.2
      w_nonneg := fun idx => G.w_nonneg _
      adj := fun x => (List.finRange el.length).filter fun idx =>
        decide ((el[idx]).1 = x ∨ (el[idx]).2.1 = x)
      adj_mem := fun _ _ => by simp
      adj_nodup := fun _ => (List.nodup_finRange _).filter _
      adj_sum_len := by
        have hcount : ∀ x : Fin (blockSize P B),
            ((List.finRange el.length).filter fun idx =>
              decide ((el[idx]).1 = x ∨ (el[idx]).2.1 = x)).length =
            ∑ idx : Fin el.length, if (el[idx]).1 = x ∨ (el[idx]).2.1 = x then 1 else 0 := by
          intro x
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          rw [show ((List.finRange _).filter _).toFinset =
            Finset.univ.filter (fun idx : Fin el.length => (el[idx]).1 = x ∨ (el[idx]).2.1 = x) by ext i; simp]
          rw [Finset.card_filter]
        simp_rw [hcount]; rw [Finset.sum_comm]
        calc _ ≤ ∑ _idx : Fin el.length, 2 := by
              apply Finset.sum_le_sum; intro idx _
              calc _ ≤ ∑ x : Fin (blockSize P B), ((if (el[idx]).1 = x then 1 else 0) +
                      (if (el[idx]).2.1 = x then 1 else 0)) := by
                    apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
                _ = 2 := by rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq]
          _ = 2 * el.length := by simp [mul_comm] }

theorem blockMultigraph_connected (B : Fin P.numBlocks) :
    ∀ x y : Fin (blockMultigraph P B).n, (blockMultigraph P B).Reachable x y := by
  classical
  intro x y
  let zx := (blockStateEquiv P B x).1
  let zy := (blockStateEquiv P B y).1
  have hsame : P.InSameBlock zx zy := by
    rw [← P.blockOf_eq_iff]
    exact (blockStateEquiv P B x).2.trans (blockStateEquiv P B y).2.symm
  -- Lift `ReflTransGen` of intrastate arcs into `(blockMultigraph P B).Reachable`:
  have hlift : ∀ (a b : StateVertex P), P.InSameBlock a b →
      ∀ (ha : P.blockOf a = B) (hb : P.blockOf b = B),
        (blockMultigraph P B).Reachable
          ((blockStateEquiv P B).symm ⟨a, ha⟩)
          ((blockStateEquiv P B).symm ⟨b, hb⟩) := by
    intro a b hab
    induction hab with
    | refl => intro ha hb; exact (blockMultigraph P B).reachable_refl _
    | @tail c d _ hstep ih =>
      intro ha hd
      obtain ⟨e, he⟩ := hstep
      have hcd : P.blockOf c = P.blockOf d := (P.blockOf_eq_iff c d).mpr (Relation.ReflTransGen.single ⟨e, he⟩)
      have hc : P.blockOf c = B := hcd.trans hd
      have h1 := ih ha hc
      let ic := (blockStateEquiv P B).symm ⟨c, hc⟩
      let id_ := (blockStateEquiv P B).symm ⟨d, hd⟩
      have hmem : (ic, id_, e) ∈ blockEdgeList P B := by
        apply (mem_blockEdgeList P B ic id_ e).mpr
        simpa [ic, id_] using he
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      have hstep_b : (blockMultigraph P B).EdgeStep ic id_ ⟨idx, hidx⟩ := by
        left; change (blockEdgeList P B)[idx].1 = ic ∧ (blockEdgeList P B)[idx].2.1 = id_
        rw [heq]; exact ⟨rfl, rfl⟩
      exact (blockMultigraph P B).reachable_trans h1 ⟨.cons ⟨idx, hidx⟩ hstep_b (.nil _)⟩
  have hres := hlift zx zy hsame (blockStateEquiv P B x).2 (blockStateEquiv P B y).2
  have hx : (blockStateEquiv P B).symm ⟨zx, (blockStateEquiv P B x).2⟩ = x :=
    (blockStateEquiv P B).symm_apply_apply x
  have hy : (blockStateEquiv P B).symm ⟨zy, (blockStateEquiv P B y).2⟩ = y :=
    (blockStateEquiv P B).symm_apply_apply y
  rw [hx, hy] at hres
  exact hres

/-- Canonical MST `S_B` of bidirectional block `B`, computed by `buildMST`. -/
noncomputable def blockMST (B : Fin P.numBlocks) : SpanningTree (blockMultigraph P B) :=
  (buildMST (blockMultigraph P B) (blockMultigraph_connected P B) (blockSize_pos P B)).val

theorem blockMST_isMST (B : Fin P.numBlocks) : (blockMST P B).IsMST :=
  buildMST_isMST (blockMultigraph P B) (blockMultigraph_connected P B) (blockSize_pos P B)

/-- An undirected edge of `blockMST P B` viewed on `StateVertex P` at weight `w`. -/
def IsBlockMSTEdge (x y : StateVertex P) (w : ℝ) : Prop :=
  ∃ (B : Fin P.numBlocks) (e : Fin (blockMultigraph P B).m),
    e ∈ (blockMST P B).edges ∧
    (blockMultigraph P B).w e = w ∧
    (((blockStateEquiv P B ((blockMultigraph P B).u e)).1 = x ∧
      (blockStateEquiv P B ((blockMultigraph P B).v e)).1 = y) ∨
     ((blockStateEquiv P B ((blockMultigraph P B).u e)).1 = y ∧
      (blockStateEquiv P B ((blockMultigraph P B).v e)).1 = x))

theorem isBlockMSTEdge_symm {x y : StateVertex P} {w : ℝ}
    (h : IsBlockMSTEdge P x y w) : IsBlockMSTEdge P y x w := by
  obtain ⟨B, e, he, hw, hor⟩ := h
  exact ⟨B, e, he, hw, hor.symm⟩

/-- Every block MST edge `(x, y, w)` corresponds to bidirectional intrastate arcs `x ↔ y`
of length `w` in `P`. -/
theorem hasArc_of_isBlockMSTEdge {x y : StateVertex P} {w : ℝ}
    (h : IsBlockMSTEdge P x y w) :
    ∃ e : Fin G.m, P.HasArc x y (.intrastate e) ∧ G.w e = w := by
  classical
  obtain ⟨B, idx, _, hw, hor⟩ := h
  let t := (blockEdgeList P B)[idx]
  have hmem : t ∈ blockEdgeList P B := List.getElem_mem idx.isLt
  have harc := (mem_blockEdgeList P B t.1 t.2.1 t.2.2).mp hmem
  let i := t.1
  let j := t.2.1
  let e := t.2.2
  have hu : (blockMultigraph P B).u idx = i := rfl
  have hv : (blockMultigraph P B).v idx = j := rfl
  have hwe : G.w e = w := hw
  rw [hu, hv] at hor
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨e, harc, hwe⟩
  · exact ⟨e, P.hasArc_intrastate_symm harc, hwe⟩

/-! ### Undirected Multisource Tree Bottleneck Sweeps -/

/-- Exact postorder + preorder multisource bottleneck values on a rooted tree `F` with
parent edge weights `pw` and initial seeds `seed : Fin k → WithTop ℝ`.
Here `treeDown v = min(seed v, min_{c ∈ children v} max(treeDown c, pw c))` and
`treeAns v = min(treeDown v, max(treeAns (parent v), pw v))`. -/
noncomputable def treeDown {k : ℕ} (F : RootedTree k) (pw : Fin k → ℝ)
    (seed : Fin k → WithTop ℝ) (v : Fin k) : WithTop ℝ :=
  min (seed v) ((F.children v).attach.foldr
    (fun c acc => min (max (treeDown F pw seed c.1) (pw c.1 : WithTop ℝ)) acc) ⊤)
termination_by k - F.depth v
decreasing_by exact F.child_depth_lt c.2

noncomputable def treeAns {k : ℕ} (F : RootedTree k) (pw : Fin k → ℝ)
    (seed : Fin k → WithTop ℝ) (v : Fin k) : WithTop ℝ :=
  match hp : F.parent v with
  | none => treeDown F pw seed v
  | some p => min (treeDown F pw seed v) (max (treeAns F pw seed p) (pw v : WithTop ℝ))
termination_by F.depth v
decreasing_by
  have := F.depth_parent v p hp; omega

/-- Helper: `foldr min ⊤` is `≤` every element in the list. -/
private theorem foldr_min_le {α : Type*} (l : List α) (f : α → WithTop ℝ) :
    ∀ a ∈ l, l.foldr (fun x acc => min (f x) acc) ⊤ ≤ f a := by
  induction l with
  | nil => intro _ h; simp at h
  | cons x rest ih =>
    intro a ha
    simp only [List.foldr_cons, List.mem_cons] at ha ⊢
    rcases ha with rfl | ha'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih a ha')

/-- Helper: `treeDown` bounds every descendant `x` by `max(seed x, b_T x v)`. -/
theorem treeDown_le_of_isAncestor {H : Multigraph} (S : SpanningTree H) (root : Fin H.n)
    (seed : Fin H.n → WithTop ℝ) :
    let F := rootedOfTree S root
    let pw : Fin H.n → ℝ := fun v => match treeParentEdge S root v with | none => 0 | some e => H.w e
    ∀ v x : Fin H.n, F.IsAncestor v x →
      treeDown F pw seed v ≤ max (seed x) (b_T S x v : WithTop ℝ) := by
  intro F pw
  -- Induction on `F.depth x - F.depth v`:
  have hgen : ∀ d (v x : Fin H.n), F.IsAncestor v x → F.depth x - F.depth v = d →
      treeDown F pw seed v ≤ max (seed x) (b_T S x v : WithTop ℝ) := by
    intro d
    induction d with
    | zero =>
      intro v x hvx hd
      have hdeq : F.depth v = F.depth x := by have := hvx.1; omega
      have hveq : v = x := F.isAncestor_of_eq_depth hvx (F.isAncestor_refl x) hdeq
      subst hveq
      rw [treeDown]
      exact le_trans (min_le_left _ _) (le_max_left _ _)
    | succ d ih =>
      intro v x hvx hd
      have hlt : F.depth v < F.depth x := by have := hvx.1; omega
      let c := F.ancestorAt x (F.depth v + 1)
      have hcx : F.IsAncestor c x := F.isAncestor_ancestorAt (by omega)
      have hcd : F.depth c = F.depth v + 1 := F.depth_ancestorAt (by omega)
      have hpc : F.parent c = some v := by
        cases hp : F.parent c with
        | none => have := F.depth_root c hp; omega
        | some p =>
          have hpd := F.depth_parent c p hp
          have hpx := F.isAncestor_trans (F.isAncestor_parent hp) hcx
          rw [F.isAncestor_of_eq_depth hpx hvx (by omega)]
      have hc_mem : c ∈ F.children v := (F.mem_children_iff v c).mpr hpc
      have hih := ih c x hcx (by omega)
      -- Edge `(c, v)` is on `treePath S x v` (since `c` is between `v` and `x`)!
      have hc_on : c ∈ (treePath S x v).support := by
        rw [← treePath_reverse S v x, walk_support_reverse_mem]
        exact rootedOfTree_mem_treePath_of_isAncestor S root v x hvx c (F.isAncestor_parent hpc) hcx
      have ⟨hxc_le, hcv_le⟩ := b_T_le_of_mem_treePath S hc_on
      obtain ⟨e, heS, hstep, hpe, _, _⟩ := treeParent_some_spec S root c v hpc
      have hpw_c : pw c = b_T S c v := by
        simp only [pw, hpe]; exact (b_T_of_edge S heS hstep).symm
      rw [treeDown]
      refine le_trans (min_le_right _ _) ?_
      have hfold := foldr_min_le (F.children v).attach
        (fun ch => max (treeDown F pw seed ch.1) (pw ch.1 : WithTop ℝ))
        ⟨c, hc_mem⟩ (List.mem_attach _ _)
      refine le_trans hfold ?_
      rw [hpw_c]
      refine max_le ?_ (le_trans (WithTop.coe_le_coe.mpr hcv_le) (le_max_right _ _))
      refine hih.trans (max_le (le_max_left _ _) ?_)
      exact le_trans (WithTop.coe_le_coe.mpr hxc_le) (le_max_right _ _)
  intro v x hvx; exact hgen _ v x hvx rfl

/-- Exact multisource bottleneck upper bound for `treeAns` on any spanning tree `S`:
for EVERY `x, v`, `treeAns v ≤ max(seed x, b_T S x v)`! -/
theorem treeAns_le_max_b_T {H : Multigraph} (S : SpanningTree H) (root : Fin H.n)
    (seed : Fin H.n → WithTop ℝ) :
    let F := rootedOfTree S root
    let pw : Fin H.n → ℝ := fun v => match treeParentEdge S root v with | none => 0 | some e => H.w e
    ∀ v x : Fin H.n, treeAns F pw seed v ≤ max (seed x) (b_T S x v : WithTop ℝ) := by
  intro F pw
  -- Induction on `F.depth v`:
  have hgen : ∀ d (v x : Fin H.n), F.depth v = d →
      treeAns F pw seed v ≤ max (seed x) (b_T S x v : WithTop ℝ) := by
    intro d
    induction d with
    | zero =>
      intro v x hdv
      cases hp : F.parent v with
      | none =>
        have hvr := (treeParent_eq_none_iff S root v).mp hp
        rw [treeAns]; split
        · rw [hvr]; exact treeDown_le_of_isAncestor S root seed root x (rootedOfTree_isAncestor_root S root x)
        · next p heq => rw [hp] at heq; cases heq
      | some p => have := F.depth_parent v p hp; omega
    | succ d ih =>
      intro v x hdv
      by_cases hanc : F.IsAncestor v x
      · -- `x` is in `v`'s subtree: `treeAns v ≤ treeDown v ≤ max(seed x, b_T x v)`!
        cases hp : F.parent v with
        | none => have := F.depth_root v hp; omega
        | some p =>
          rw [treeAns]; split
          · next heq => rw [hp] at heq; cases heq
          · next p' heq =>
            exact le_trans (min_le_left _ _) (treeDown_le_of_isAncestor S root seed v x hanc)
      · -- `x` is NOT in `v`'s subtree, so `p = parent v` lies on `treePath S x v`!
        cases hp : F.parent v with
        | none =>
          have hvr := (treeParent_eq_none_iff S root v).mp hp
          rw [hvr] at hanc; exact absurd (rootedOfTree_isAncestor_root S root x) hanc
        | some p =>
          obtain ⟨e, heS, hstep, hpe, hdep, htp_vr⟩ := treeParent_some_spec S root v p hp
          have hp_on : p ∈ (treePath S x v).support := by
            have hv_not_xr : v ∉ (treePath S x root).support := by
              intro hvm
              have hanc_of_mem : ∀ k (u : Fin H.n), F.depth u = k →
                  ∀ a ∈ (treePath S u root).support, F.IsAncestor a u := by
                intro k
                induction k with
                | zero =>
                  intro u hu a ha
                  cases hpu : F.parent u with
                  | none =>
                    have hur := (treeParent_eq_none_iff S root u).mp hpu
                    subst hur; rw [treePath_self] at ha
                    simp only [Multigraph.Walk.support, List.mem_singleton] at ha; subst ha
                    exact F.isAncestor_refl _
                  | some q => have := F.depth_parent u q hpu; omega
                | succ k ihk =>
                  intro u hu a ha
                  cases hpu : F.parent u with
                  | none => have := F.depth_root u hpu; omega
                  | some q =>
                    obtain ⟨_, _, _, _, _, htpq⟩ := treeParent_some_spec S root u q hpu
                    rw [htpq] at ha
                    simp only [Multigraph.Walk.support, List.mem_cons] at ha
                    rcases ha with rfl | ha'
                    · exact F.isAncestor_refl _
                    · exact F.isAncestor_trans (ihk q (by have := F.depth_parent u q hpu; omega) a ha')
                        (F.isAncestor_parent hpu)
              exact hanc (hanc_of_mem _ x rfl v hvm)
            have he_not_xr : e ∉ (treePath S x root).edgeList := by
              intro hem
              have haux : ∀ {a c : Fin H.n} (w : H.Walk a c),
                  e ∈ w.edgeList → H.u e ∈ w.support ∧ H.v e ∈ w.support := by
                intro a c w hw
                induction w with
                | nil _ => simp only [Multigraph.Walk.edgeList] at hw; cases hw
                | cons e' hst r ihr =>
                  simp only [Multigraph.Walk.edgeList, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ r.head_mem_support⟩
                    · exact ⟨List.mem_cons_of_mem _ r.head_mem_support, List.mem_cons_self⟩
                  · obtain ⟨hu, hv⟩ := ihr hw'
                    exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
              obtain ⟨hu, hv⟩ := haux (treePath S x root) hem
              rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hv_not_xr hu; exact hv_not_xr hv
            have he_vr : e ∈ (treePath S v root).edgeList := by rw [htp_vr]; exact List.mem_cons_self
            have hsep_vr := treePath_edge_separates S he_vr
            rw [mem_treePath_edgeList_iff_separates S heS x root] at he_not_xr
            have he_xv : e ∈ (treePath S x v).edgeList := by
              rw [mem_treePath_edgeList_iff_separates S heS x v]
              by_cases hxF : x ∈ fundamentalCut S e
              · rcases hsep_vr with ⟨hvF, hrF⟩ | ⟨hvF, hrF⟩
                · exact absurd (Or.inl ⟨hxF, hrF⟩) he_not_xr
                · exact Or.inl ⟨hxF, hvF⟩
              · rcases hsep_vr with ⟨hvF, hrF⟩ | ⟨hvF, hrF⟩
                · exact Or.inr ⟨hxF, hvF⟩
                · exact absurd (Or.inr ⟨hxF, hrF⟩) he_not_xr
            have haux : ∀ {a c : Fin H.n} (w : H.Walk a c),
                e ∈ w.edgeList → H.u e ∈ w.support ∧ H.v e ∈ w.support := by
              intro a c w hw
              induction w with
              | nil _ => simp only [Multigraph.Walk.edgeList] at hw; cases hw
              | cons e' hst r ihr =>
                simp only [Multigraph.Walk.edgeList, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ r.head_mem_support⟩
                  · exact ⟨List.mem_cons_of_mem _ r.head_mem_support, List.mem_cons_self⟩
                · obtain ⟨hu, hv⟩ := ihr hw'
                  exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
            obtain ⟨hu, hv⟩ := haux (treePath S x v) he_xv
            rcases hstep with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hv; exact hu
          have ⟨hxp_le, hpv_le⟩ := b_T_le_of_mem_treePath S hp_on
          have hpw_v : pw v = b_T S p v := by
            simp only [pw, hpe]; exact (b_T_of_edge S heS (H.edgeStep_symm hstep)).symm
          have hih := ih p x (by have := F.depth_parent v p hp; omega)
          rw [treeAns]; split
          · next heq => rw [hp] at heq; cases heq
          · next p' heq =>
            rw [hp] at heq
            have hp_eq : p = p' := Option.some.inj heq
            subst hp_eq
            refine le_trans (min_le_right _ _) ?_
            rw [hpw_v]
            refine max_le ?_ (le_trans (WithTop.coe_le_coe.mpr hpv_le) (le_max_right _ _))
            exact hih.trans (max_le (le_max_left _ _) (le_trans (WithTop.coe_le_coe.mpr hxp_le) (le_max_right _ _)))
  intro v x; exact hgen _ v x rfl

end BlockMSTAndJoins

/-! ## Section 5: Lemma 5.9 (`lem:join`) — Exact Threshold SCC Equivalence -/

section Lemma5_9

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-- Vertices of the threshold join graph: state vertices plus one auxiliary vertex per pivot. -/
abbrev JoinVertex (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :=
  StateVertex (localRadialParams G T D) ⊕ { p : Fin (reducedGraph G T).n // p ∈ D.A }

/-- Undirected edges of the threshold join graph at monotone threshold predicate `leW : ℝ → Prop`
(used both for `leW w := w ≤ W` and for `leW w := w < W` with `W > 0`):
1. Block MST edges with weight satisfying `leW`.
2. State-to-owner-auxiliary edges for states with finite `theta z` satisfying `leW`.
3. Pivot corridor edges of `T_A` with weight satisfying `leW`. -/
def JoinEdge (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (leW : ℝ → Prop) : JoinVertex G T D → JoinVertex G T D → Prop
  | .inl x, .inl y => ∃ w : ℝ, IsBlockMSTEdge (localRadialParams G T D) x y w ∧ leW w
  | .inl z, .inr p =>
      D.owner ((localRadialParams G T D).statePhys z) = p.1 ∧
      ∃ th : ℝ, theta (localRadialParams G T D) z = (th : WithTop ℝ) ∧ leW th
  | .inr p, .inl z =>
      D.owner ((localRadialParams G T D).statePhys z) = p.1 ∧
      ∃ th : ℝ, theta (localRadialParams G T D) z = (th : WithTop ℝ) ∧ leW th
  | .inr p, .inr q => CorridorStep D leW p.1 q.1

theorem joinEdge_symm
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} {a b : JoinVertex G T D} (h : JoinEdge G T D leW a b) :
    JoinEdge G T D leW b a := by
  cases a with
  | inl x =>
    cases b with
    | inl y => obtain ⟨w, hbm, hlw⟩ := h; exact ⟨w, isBlockMSTEdge_symm _ hbm, hlw⟩
    | inr p => exact h
  | inr p =>
    cases b with
    | inl z => exact h
    | inr q => exact corridorStep_symm D h

/-- Undirected connectivity between two states in the threshold join graph. -/
def JoinConnected (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (leW : ℝ → Prop) (x y : StateVertex (localRadialParams G T D)) : Prop :=
  Relation.ReflTransGen (JoinEdge G T D leW) (.inl x) (.inl y)

/-- Directed reachability in the local state graph using only arcs of length satisfying `leW`. -/
def DirThresholdReach (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (leW : ℝ → Prop) (x y : StateVertex (localRadialParams G T D)) : Prop :=
  ∃ q : (localRadialParams G T D).StateWalk x y, leW q.maxArcLen

/-- Directed strong connectivity (same SCC) at threshold `leW`. -/
def DirThresholdSCC (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (leW : ℝ → Prop) (x y : StateVertex (localRadialParams G T D)) : Prop :=
  DirThresholdReach G T D leW x y ∧ DirThresholdReach G T D leW y x

theorem dirThresholdReach_refl
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (x : StateVertex (localRadialParams G T D)) :
    DirThresholdReach G T D leW x x := ⟨.nil x, hle0⟩

theorem dirThresholdReach_trans
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} {x y z : StateVertex (localRadialParams G T D)}
    (h1 : DirThresholdReach G T D leW x y) (h2 : DirThresholdReach G T D leW y z) :
    DirThresholdReach G T D leW x z := by
  obtain ⟨q₁, hq₁⟩ := h1
  obtain ⟨q₂, hq₂⟩ := h2
  refine ⟨q₁.append q₂, ?_⟩
  rw [RadialParams.StateWalk.maxArcLen_append]
  rcases le_total q₁.maxArcLen q₂.maxArcLen with h | h
  · rw [max_eq_right h]; exact hq₂
  · rw [max_eq_left h]; exact hq₁

theorem dirThresholdSCC_refl
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (x : StateVertex (localRadialParams G T D)) :
    DirThresholdSCC G T D leW x x :=
  ⟨dirThresholdReach_refl G T D hle0 x, dirThresholdReach_refl G T D hle0 x⟩

theorem dirThresholdSCC_symm
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} {x y : StateVertex (localRadialParams G T D)}
    (h : DirThresholdSCC G T D leW x y) : DirThresholdSCC G T D leW y x :=
  ⟨h.2, h.1⟩

theorem dirThresholdSCC_trans
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} {x y z : StateVertex (localRadialParams G T D)}
    (h1 : DirThresholdSCC G T D leW x y) (h2 : DirThresholdSCC G T D leW y z) :
    DirThresholdSCC G T D leW x z :=
  ⟨dirThresholdReach_trans G T D h1.1 h2.1, dirThresholdReach_trans G T D h2.2 h1.2⟩

/-- **Owner-Tree Climbing**: From `(D.owner v, outNative)` to `(v, outNative)` via a macro-free
walk of bottleneck `≤ D.r v`. -/
theorem owner_tree_climb
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (v : Fin (reducedGraph G T).n) :
    let P := localRadialParams G T D
    ∃ q : P.StateWalk (P.outNativeState (D.owner v)) (P.outNativeState v),
      q.isMacroFree ∧ q.maxArcLen ≤ D.r v := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  let P := localRadialParams G T D
  let p := D.owner v
  have hown_tp : ∀ z ∈ (treePath T' p v).support, D.owner z = p := by
    intro z hz
    obtain ⟨wk, hwk⟩ := D.owner_reachable v
    have htp_own : WalkUsesOnly (T'.edges \ D.cutEdges) (treePath T' p v) := by
      rw [← treePath_reverse T' v p, walkUsesOnly_reverse, walkUsesOnly_iff_mem_edgeList]
      intro e he
      have he_wk := treePath_edgeList_subset_of_walk T' wk (walkUsesOnly_mono Finset.sdiff_subset hwk) he
      exact (walkUsesOnly_iff_mem_edgeList _ wk).mp hwk e he_wk
    have hsp := treePath_split T' hz
    have hpz_own : WalkUsesOnly (T'.edges \ D.cutEdges) (treePath T' p z) :=
      ((walkUsesOnly_append _ _).mp (hsp ▸ htp_own)).1
    exact ((D.owner_eq_iff z p).mpr (reachableIn_symm ⟨treePath T' p z, hpz_own⟩)).trans
      (D.owner_self_of_mem_A p (D.owner_mem_A v))
  have hclimb : ∀ {a b : Fin G'.n} (w : G'.toMultigraph.Walk a b),
      (∀ z ∈ (treePath T' p b).support, D.owner z = p) →
      a ∈ (treePath T' p b).support → w = treePath T' a b →
      ∃ q : P.StateWalk (P.outNativeState a) (P.outNativeState b),
        q.isMacroFree ∧ q.maxArcLen ≤ w.maxEdge := by
    intro a b w
    induction w with
    | nil _ => intro _ _ _; exact ⟨.nil _, trivial, le_refl 0⟩
    | cons e hstep rest ih =>
      rename_i a₀ a₁ v₀
      intro hown_b ha₀ hweq
      have hsp0 := treePath_split T' ha₀
      have ha₁ : a₁ ∈ (treePath T' p v₀).support := by
        rw [← hsp0, walk_support_append_mem]; right
        rw [← hweq]; exact List.mem_cons_of_mem _ rest.head_mem_support
      have hrest_eq : rest = treePath T' a₁ v₀ := by
        have hnd := treePath_nodup T' a₀ v₀; rw [← hweq] at hnd
        have hu := treePath_usesOnly T' a₀ v₀; rw [← hweq] at hu
        exact treePath_unique T' rest (List.nodup_cons.mp hnd).2 hu.2
      have hown0 : D.owner a₀ = p := hown_b a₀ ha₀
      have hown1 : D.owner a₁ = p := hown_b a₁ ha₁
      have hrad_e : P.isMacro e = false := by
        by_contra hm
        have hmT : localIsMacro G T D e = true := by
          cases h : localIsMacro G T D e
          · exfalso; exact hm h
          · rfl
        have hne := ((localIsMacro_iff G T D e).mp hmT).1
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (hown0.trans hown1.symm)
        · exact hne (hown1.trans hown0.symm)
      have ha0_on_pa1 : a₀ ∈ (treePath T' p a₁).support := by
        have hsp_pa0 := treePath_split T' ha₀
        rw [← hweq] at hsp_pa0
        have hnd_pv := treePath_nodup T' p v₀; rw [← hsp_pa0] at hnd_pv
        have hconcat : (treePath T' p a₀).append (.cons e hstep (.nil a₁)) = treePath T' p a₁ := by
          have hnd_pa1 : ((treePath T' p a₀).append (.cons e hstep (.nil a₁))).support.Nodup := by
            have hassoc : ∀ {x₁ x₂ : Fin G'.n} (q : G'.toMultigraph.Walk x₁ x₂)
                (h : G'.toMultigraph.EdgeStep x₂ a₁ e),
                (q.append (.cons e h (.nil a₁))).append rest = q.append (.cons e h rest) := by
              intro x₁ x₂ q h; induction q with
              | nil _ => rfl
              | cons _ _ r ihr => simp [Multigraph.Walk.append, ihr]
            exact walk_append_nodup_left _ rest ((hassoc (treePath T' p a₀) hstep).symm ▸ hnd_pv)
          have heT' : e ∈ T'.edges := by have := treePath_usesOnly T' a₀ v₀; rw [← hweq] at this; exact this.1
          exact treePath_unique T' _ hnd_pa1
            ((walkUsesOnly_append _ _).mpr ⟨treePath_usesOnly T' p a₀, heT', trivial⟩)
        rw [← hconcat, walk_support_append_mem]
        exact Or.inr List.mem_cons_self
      have hr01 : D.r a₀ ≤ D.r a₁ := by
        simp only [OwnerDecomp.r_eq]; rw [hown0, hown1, b_T_comm T' a₀ p, b_T_comm T' a₁ p]
        exact (b_T_le_of_mem_treePath T' ha0_on_pa1).1
      have ha₁_notA : a₁ ∉ D.A := by
        intro ha1A
        have ha1p : a₁ = p := (D.owner_self_of_mem_A a₁ ha1A).symm.trans hown1
        have hsp_pa0 := treePath_split T' ha₀; rw [← hweq] at hsp_pa0
        have hnd_pv := treePath_nodup T' p v₀; rw [← hsp_pa0] at hnd_pv
        have hdup : ∀ {x₁ x₂ x₃ : Fin G'.n} (p₁ : G'.toMultigraph.Walk x₁ x₂) (p₂ : G'.toMultigraph.Walk x₂ x₃),
            (p₁.append p₂).support.Nodup → x₁ ∈ p₂.support → x₁ = x₂ := by
          intro x₁ x₂ x₃ p₁ p₂ hnp hx1
          cases p₁ with
          | nil _ => rfl
          | cons _ _ r =>
            simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnp
            exact absurd ((walk_support_append_mem r p₂ x₁).mpr (Or.inr hx1)) hnp.1
        have hp_in_cons : p ∈ (Multigraph.Walk.cons e hstep rest).support :=
          List.mem_cons_of_mem _ (ha1p ▸ rest.head_mem_support)
        have hpa0 := hdup (treePath T' p a₀) (.cons e hstep rest) hnd_pv hp_in_cons
        have hnd0 := treePath_nodup T' a₀ v₀; rw [← hweq] at hnd0
        exact (List.nodup_cons.mp hnd0).1 (hpa0.symm.trans ha1p.symm ▸ rest.head_mem_support)
      have ha1_pos : 0 < P.coord a₁ := (P.coord_pos_iff a₁).mpr ha₁_notA
      obtain ⟨k, harc, hnm, hlen_k⟩ : ∃ k : ArcKind G'.m,
          P.HasArc (P.outNativeState a₀) (P.outNativeState a₁) k ∧ k.isMacro = false ∧ P.arcLen k = G'.w e := by
        by_cases ha0_piv : a₀ ∈ P.pivots
        · have hpiv : P.isPivotRadial e = true := by
            rw [P.isPivotRadial_iff]; refine ⟨hrad_e, ?_⟩
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ha0_piv; exact Or.inr ha0_piv
          exact ⟨.pivotRadial e, ⟨hpiv, hstep, Or.inr ⟨ha0_piv, rfl, ha1_pos, rfl⟩⟩, rfl, rfl⟩
        · have ha0_pos : 0 < P.coord a₀ := (P.coord_pos_iff a₀).mpr ha0_piv
          by_cases hnear : P.isNearRadial e = true
          · have hanc := P.compAnchor_eq_of_nearEdge hnear hstep
            have hsh_le : P.nativeShell a₀ ≤ P.nativeShell a₁ := by
              by_contra hgt; push Not at hgt
              have ⟨h0_lo, _⟩ := P.nativeShell_spec ha0_pos
              have ⟨_, h1_hi⟩ := P.nativeShell_spec ha1_pos
              have hpow : (P.K : ℝ) ^ (P.nativeShell a₁ + 1) ≤ (P.K : ℝ) ^ (P.nativeShell a₀) :=
                pow_le_pow_right₀ (by linarith [P.K_real_ge_two]) (by omega)
              have := mul_le_mul_of_nonneg_left hpow (le_of_lt (P.compAnchor_pos ha0_pos))
              rw [hanc] at h0_lo this
              change P.coord a₀ ≤ P.coord a₁ at hr01
              linarith
            rcases lt_or_eq_of_le hsh_le with hlt | heq
            · exact ⟨.nearTransfer e, ⟨hnear, hstep, Or.inr ⟨rfl, rfl, hlt⟩⟩, rfl, rfl⟩
            · exact ⟨.intrastate e, ⟨hnear, hstep, Or.inr ⟨rfl, rfl, heq⟩⟩, rfl, rfl⟩
          · have hfar : P.isFarPosRadial e = true := by
              classical
              simp only [RadialParams.isFarPosRadial, decide_eq_true_eq, hrad_e,
                Bool.eq_false_iff.mpr hnear, true_and, and_true]
              rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨ha0_pos, ha1_pos⟩; exact ⟨ha1_pos, ha0_pos⟩
            have hfar_gt := ((P.isFarPosRadial_iff e).mp hfar).2.2.2
            have hasc : (P.K : ℝ) ^ 2 * P.coord a₀ < P.coord a₁ := by
              have hnot_desc : ¬ ((P.K : ℝ) ^ 2 * P.coord a₁ < P.coord a₀) := by
                have hK2 : (1 : ℝ) ≤ (P.K : ℝ) ^ 2 := by nlinarith [P.K_real_ge_two]
                change P.coord a₀ ≤ P.coord a₁ at hr01; nlinarith
              rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hfar_gt.resolve_left hnot_desc
              · exact hfar_gt.resolve_right hnot_desc
            exact ⟨.farTransfer e, ⟨hfar, hstep, Or.inr ⟨rfl, rfl, hasc⟩⟩, rfl, rfl⟩
      obtain ⟨qrest, hqmf, hqmax⟩ := ih hown_b ha₁ hrest_eq
      refine ⟨.cons k harc qrest, ⟨hnm, hqmf⟩, ?_⟩
      simp only [RadialParams.StateWalk.maxArcLen, Multigraph.Walk.maxEdge, hlen_k]
      exact max_le_max_left _ hqmax
  obtain ⟨q, hqmf, hqmax⟩ := hclimb (treePath T' p v) hown_tp (treePath T' p v).head_mem_support rfl
  refine ⟨q, hqmf, ?_⟩
  have heq : (treePath T' p v).maxEdge = D.r v := by rw [D.r_eq]; exact b_T_comm T' p v
  exact hqmax.trans heq.le

/-- **Owner-Tree Descent**: From `(v, inNative)` to `(D.owner v, inNative)` via a macro-free
walk of bottleneck `≤ D.r v`. -/
theorem owner_tree_descend
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (v : Fin (reducedGraph G T).n) :
    let P := localRadialParams G T D
    ∃ q : P.StateWalk (P.inNativeState v) (P.inNativeState (D.owner v)),
      q.isMacroFree ∧ q.maxArcLen ≤ D.r v := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  let P := localRadialParams G T D
  let p := D.owner v
  have hown_tp : ∀ z ∈ (treePath T' v p).support, D.owner z = p := by
    intro z hz
    obtain ⟨wk, hwk⟩ := D.owner_reachable v
    have htp_own : WalkUsesOnly (T'.edges \ D.cutEdges) (treePath T' v p) := by
      rw [walkUsesOnly_iff_mem_edgeList]
      intro e he
      have he_wk := treePath_edgeList_subset_of_walk T' wk (walkUsesOnly_mono Finset.sdiff_subset hwk) he
      exact (walkUsesOnly_iff_mem_edgeList _ wk).mp hwk e he_wk
    have hsp := treePath_split T' hz
    have hzp_own : WalkUsesOnly (T'.edges \ D.cutEdges) (treePath T' z p) :=
      ((walkUsesOnly_append _ _).mp (hsp ▸ htp_own)).2
    exact ((D.owner_eq_iff z p).mpr ⟨treePath T' z p, hzp_own⟩).trans
      (D.owner_self_of_mem_A p (D.owner_mem_A v))
  have hdesc : ∀ {a b : Fin G'.n} (w : G'.toMultigraph.Walk a b),
      (∀ z ∈ (treePath T' v b).support, D.owner z = b) →
      a ∈ (treePath T' v b).support → w = treePath T' a b →
      ∃ q : P.StateWalk (P.inNativeState a) (P.inNativeState b),
        q.isMacroFree ∧ q.maxArcLen ≤ w.maxEdge := by
    intro a b w
    induction w with
    | nil _ => intro _ _ _; exact ⟨.nil _, trivial, le_refl 0⟩
    | cons e hstep rest ih =>
      rename_i a₀ a₁ p₀
      intro hown_b ha₀ hweq
      have hsp0 := treePath_split T' ha₀
      have ha₁ : a₁ ∈ (treePath T' v p₀).support := by
        rw [← hsp0, walk_support_append_mem]; right
        rw [← hweq]; exact List.mem_cons_of_mem _ rest.head_mem_support
      have hrest_eq : rest = treePath T' a₁ p₀ := by
        have hnd := treePath_nodup T' a₀ p₀; rw [← hweq] at hnd
        have hu := treePath_usesOnly T' a₀ p₀; rw [← hweq] at hu
        exact treePath_unique T' rest (List.nodup_cons.mp hnd).2 hu.2
      have hown0 : D.owner a₀ = p₀ := hown_b a₀ ha₀
      have hown1 : D.owner a₁ = p₀ := hown_b a₁ ha₁
      have hrad_e : P.isMacro e = false := by
        by_contra hm
        have hmT : localIsMacro G T D e = true := by
          cases h : localIsMacro G T D e
          · exfalso; exact hm h
          · rfl
        have hne := ((localIsMacro_iff G T D e).mp hmT).1
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (hown0.trans hown1.symm)
        · exact hne (hown1.trans hown0.symm)
      have ha0_notA : a₀ ∉ D.A := by
        intro ha0A
        have ha0p : a₀ = p₀ := (D.owner_self_of_mem_A a₀ ha0A).symm.trans hown0
        have hnd0 := treePath_nodup T' a₀ p₀; rw [← hweq] at hnd0
        exact (List.nodup_cons.mp hnd0).1 (ha0p ▸ rest.last_mem_support)
      have ha0_pos : 0 < P.coord a₀ := (P.coord_pos_iff a₀).mpr ha0_notA
      have hr10 : D.r a₁ ≤ D.r a₀ := by
        simp only [OwnerDecomp.r_eq]; rw [hown0, hown1]
        have ha1_in : a₁ ∈ (treePath T' a₀ p₀).support := by
          rw [← hweq]; exact List.mem_cons_of_mem _ rest.head_mem_support
        exact (b_T_le_of_mem_treePath T' ha1_in).2
      obtain ⟨k, harc, hnm, hlen_k⟩ : ∃ k : ArcKind G'.m,
          P.HasArc (P.inNativeState a₀) (P.inNativeState a₁) k ∧ k.isMacro = false ∧ P.arcLen k = G'.w e := by
        by_cases ha1_piv : a₁ ∈ P.pivots
        · have hpiv : P.isPivotRadial e = true := by
            rw [P.isPivotRadial_iff]; refine ⟨hrad_e, ?_⟩
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ha1_piv; exact Or.inl ha1_piv
          exact ⟨.pivotRadial e, ⟨hpiv, hstep, Or.inl ⟨ha0_pos, rfl, ha1_piv, rfl⟩⟩, rfl, rfl⟩
        · have ha1_pos : 0 < P.coord a₁ := (P.coord_pos_iff a₁).mpr ha1_piv
          by_cases hnear : P.isNearRadial e = true
          · have hanc := P.compAnchor_eq_of_nearEdge hnear hstep
            have hsh_le : P.nativeShell a₁ ≤ P.nativeShell a₀ := by
              by_contra hgt; push Not at hgt
              have ⟨h1_lo, _⟩ := P.nativeShell_spec ha1_pos
              have ⟨_, h0_hi⟩ := P.nativeShell_spec ha0_pos
              have hpow : (P.K : ℝ) ^ (P.nativeShell a₀ + 1) ≤ (P.K : ℝ) ^ (P.nativeShell a₁) :=
                pow_le_pow_right₀ (by linarith [P.K_real_ge_two]) (by omega)
              have := mul_le_mul_of_nonneg_left hpow (le_of_lt (P.compAnchor_pos ha0_pos))
              rw [hanc] at h0_hi this
              change P.coord a₁ ≤ P.coord a₀ at hr10
              linarith
            rcases lt_or_eq_of_le hsh_le with hlt | heq
            · exact ⟨.nearTransfer e, ⟨hnear, hstep, Or.inl ⟨rfl, rfl, hlt⟩⟩, rfl, rfl⟩
            · exact ⟨.intrastate e, ⟨hnear, hstep, Or.inl ⟨rfl, rfl, heq.symm⟩⟩, rfl, rfl⟩
          · have hfar : P.isFarPosRadial e = true := by
              classical
              simp only [RadialParams.isFarPosRadial, decide_eq_true_eq, hrad_e,
                Bool.eq_false_iff.mpr hnear, true_and, and_true]
              rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨ha0_pos, ha1_pos⟩; exact ⟨ha1_pos, ha0_pos⟩
            have hfar_gt := ((P.isFarPosRadial_iff e).mp hfar).2.2.2
            have hdesc_gt : (P.K : ℝ) ^ 2 * P.coord a₁ < P.coord a₀ := by
              have hnot_asc : ¬ ((P.K : ℝ) ^ 2 * P.coord a₀ < P.coord a₁) := by
                have hK2 : (1 : ℝ) ≤ (P.K : ℝ) ^ 2 := by nlinarith [P.K_real_ge_two]
                change P.coord a₁ ≤ P.coord a₀ at hr10; nlinarith
              rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hfar_gt.resolve_right hnot_asc
              · exact hfar_gt.resolve_left hnot_asc
            exact ⟨.farTransfer e, ⟨hfar, hstep, Or.inl ⟨rfl, rfl, hdesc_gt⟩⟩, rfl, rfl⟩
      obtain ⟨qrest, hqmf, hqmax⟩ := ih hown_b ha₁ hrest_eq
      refine ⟨.cons k harc qrest, ⟨hnm, hqmf⟩, ?_⟩
      simp only [RadialParams.StateWalk.maxArcLen, Multigraph.Walk.maxEdge, hlen_k]
      exact max_le_max_left _ hqmax
  obtain ⟨q,hq,hbound⟩ := hdesc (treePath T' v p) hown_tp (treePath T' v p).head_mem_support rfl
  refine ⟨q,hq,?_⟩
  rw [D.r_eq]
  exact hbound

/-- Traversing a single corridor edge `e ∈ D.cutEdges` at threshold `leW` yields bidirectional
directed `leW`-walks connecting all 4 pivot copies of its two endpoint pivots! -/
theorem corridorStep_dirThresholdSCC (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    {p q : Fin (reducedGraph G T).n} (hstep : CorridorStep D leW p q) :
    let P := localRadialParams G T D
    DirThresholdSCC G T D leW (P.outNativeState p) (P.outNativeState q) ∧
    DirThresholdSCC G T D leW (P.inNativeState p) (P.outNativeState p) ∧
    DirThresholdSCC G T D leW (P.inNativeState q) (P.outNativeState q) := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  let P := localRadialParams G T D
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  obtain ⟨e, he_cut, hle_e, hor⟩ := hstep
  have he_mac : P.isMacro e = true := local_cutEdge_isMacro G T D he_cut
  obtain ⟨p₁, _, p₂, _, hp12, _, _, hor'⟩ := D.corridor_cut_spec e he_cut
  have hown_ne : D.owner (G'.u e) ≠ D.owner (G'.v e) := by
    rcases hor' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2]] <;> [exact hp12; exact Ne.symm hp12]
  have hint := D.intercell_bounds hmst' (Or.inl ⟨rfl, rfl⟩) hown_ne
  have hcross : ∀ (x y : Fin G'.n), G'.toMultigraph.EdgeStep x y e → D.r x ≤ G'.w e → D.r y ≤ G'.w e →
      DirThresholdReach G T D leW (P.outNativeState (D.owner x)) (P.inNativeState (D.owner y)) := by
    intro x y hst hrx hry
    obtain ⟨qc, _, hqc_max⟩ := owner_tree_climb G T D x
    obtain ⟨qd, _, hqd_max⟩ := owner_tree_descend G T D y
    have hmacro : P.HasArc (P.outNativeState x) (P.inNativeState y) (.macroReset e) :=
      ⟨he_mac, hst, rfl⟩
    refine ⟨qc.append (.cons (.macroReset e) hmacro qd), ?_⟩
    rw [RadialParams.StateWalk.maxArcLen_append, RadialParams.StateWalk.maxArcLen, RadialParams.arcLen]
    exact hdown (max_le (hqc_max.trans hrx) (max_le (le_refl _) (hqd_max.trans hry))) hle_e
  have hsw : ∀ r : Fin G'.n, DirThresholdReach G T D leW (P.inNativeState r) (P.outNativeState r) := by
    intro r
    have harc : P.HasArc (P.inNativeState r) (P.outNativeState r) .phaseSwitch := ⟨rfl, rfl, rfl⟩
    exact ⟨.cons .phaseSwitch harc (.nil (P.outNativeState r)), by
      simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen, max_self]; exact hle0⟩
  have h_pq : DirThresholdReach G T D leW (P.outNativeState p) (P.inNativeState q) := by
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hu, ← hv]; exact hcross (G'.u e) (G'.v e) (Or.inl ⟨rfl, rfl⟩) hint.1 hint.2.1
    · rw [← hu, ← hv]; exact hcross (G'.v e) (G'.u e) (Or.inr ⟨rfl, rfl⟩) hint.2.1 hint.1
  have h_qp : DirThresholdReach G T D leW (P.outNativeState q) (P.inNativeState p) := by
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hu, ← hv]; exact hcross (G'.v e) (G'.u e) (Or.inr ⟨rfl, rfl⟩) hint.2.1 hint.1
    · rw [← hu, ← hv]; exact hcross (G'.u e) (G'.v e) (Or.inl ⟨rfl, rfl⟩) hint.1 hint.2.1
  have hp_out_to_q_out := dirThresholdReach_trans G T D h_pq (hsw q)
  have hq_out_to_p_out := dirThresholdReach_trans G T D h_qp (hsw p)
  exact ⟨⟨hp_out_to_q_out, hq_out_to_p_out⟩,
    ⟨hsw p, dirThresholdReach_trans G T D hp_out_to_q_out h_qp⟩,
    ⟨hsw q, dirThresholdReach_trans G T D hq_out_to_p_out h_pq⟩⟩

/-- Lifting `PivotTreeReachable D leW p q` to directed `leW`-SCC of `(p, outNative)` and `(q, outNative)`. -/
theorem pivotTreeReachable_dirThresholdSCC (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    {p q : Fin (reducedGraph G T).n} (hr : PivotTreeReachable D leW p q) :
    DirThresholdSCC G T D leW
      ((localRadialParams G T D).outNativeState p)
      ((localRadialParams G T D).outNativeState q) := by
  induction hr with
  | refl => exact dirThresholdSCC_refl G T D hle0 _
  | @tail r s _ hstep ih =>
    exact dirThresholdSCC_trans G T D ih (corridorStep_dirThresholdSCC G T hmst D hle0 hdown hstep).1

/-- Any directed `leW`-walk `w : x → y` keeps owner pivots in the same `leW`-component of `T_A`. -/
theorem dirWalk_owners_pivotTreeReachable (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    {x y : StateVertex (localRadialParams G T D)}
    (w : (localRadialParams G T D).StateWalk x y) (hle : leW w.maxArcLen) :
    PivotTreeReachable D leW
      (D.owner ((localRadialParams G T D).statePhys x))
      (D.owner ((localRadialParams G T D).statePhys y)) := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  induction w with
  | nil _ => exact Relation.ReflTransGen.refl
  | cons k harc rest ih =>
    rename_i x₀ y₀ z₀
    have hk_le : leW ((localRadialParams G T D).arcLen k) := hdown (le_max_left _ _) hle
    have hrest := ih (hdown (le_max_right _ _) hle)
    refine Relation.ReflTransGen.trans ?_ hrest
    cases k with
    | phaseSwitch => rw [harc.1]
    | intrastate e | nearTransfer e | farTransfer e | pivotRadial e | macroReset e =>
      have hst : G'.toMultigraph.EdgeStep
          ((localRadialParams G T D).statePhys x₀) ((localRadialParams G T D).statePhys y₀) e := harc.2.1
      by_cases hsame : D.owner ((localRadialParams G T D).statePhys x₀) =
          D.owner ((localRadialParams G T D).statePhys y₀)
      · rw [hsame]
      · have hsig_le := (D.intercell_bounds hmst' hst hsame).2.2
        exact (pivotTreeReachable_iff_sigma D hle0 hdown (D.owner_mem_A _) (D.owner_mem_A _)).mpr
          (hdown hsig_le hk_le)

/-- **Core Membership Equivalence**: If `theta z = th` with `leW th`, then `z` is in the SAME
directed `leW`-SCC as `(D.owner z.phys, outNative)`! -/
theorem theta_leW_dirThresholdSCC (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    {z : StateVertex (localRadialParams G T D)} {th : ℝ}
    (hth : theta (localRadialParams G T D) z = (th : WithTop ℝ)) (hle : leW th) :
    DirThresholdSCC G T D leW z
      ((localRadialParams G T D).outNativeState (D.owner ((localRadialParams G T D).statePhys z))) := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  let P := localRadialParams G T D
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  let pz := D.owner (P.statePhys z)
  -- Extract incoming witness `(e_in, h_in, q_in)` and outgoing witness `(e_out, y_out, q_out)`:
  have hI_le : I_star P z ≤ (th : WithTop ℝ) := hth ▸ le_max_left _ _
  have hO_le : O_star P z ≤ (th : WithTop ℝ) := hth ▸ le_max_right _ _
  obtain ⟨di, hdi⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI_le (WithTop.coe_lt_top th)))
  obtain ⟨do_, hdo⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hO_le (WithTop.coe_lt_top th)))
  have hdi_le : leW di := hdown (WithTop.coe_le_coe.mp (hdi ▸ hI_le)) hle
  have hdo_le : leW do_ := hdown (WithTop.coe_le_coe.mp (hdo ▸ hO_le)) hle
  obtain ⟨e_in, h_in, q_in, hm_in, hmf_in, hmax_in⟩ := I_star_attained P hdi.symm
  obtain ⟨e_out, y_out, q_out, hm_out, hmf_out, hmax_out⟩ := O_star_attained P hdo.symm
  have hwe_in_le : leW (G'.w e_in) := hdown (hmax_in ▸ le_max_left _ _) hdi_le
  have hqin_le : leW q_in.maxArcLen := hdown (hmax_in ▸ le_max_right _ _) hdi_le
  have hwe_out_le : leW (G'.w e_out) := hdown (hmax_out ▸ le_max_left _ _) hdo_le
  have hqout_le : leW q_out.maxArcLen := hdown (hmax_out ▸ le_max_right _ _) hdo_le
  -- 1. Forward direction `(pz, outNative) → z`:
  -- Let `t_in` be the other endpoint of macro edge `e_in`!
  obtain ⟨t_in, hst_in⟩ : ∃ t_in : Fin G'.n, G'.toMultigraph.EdgeStep t_in h_in e_in := by
    rcases hm_in.2 with h1 | h2
    · exact ⟨G'.v e_in, Or.inr ⟨h1, rfl⟩⟩
    · exact ⟨G'.u e_in, Or.inl ⟨rfl, h2⟩⟩
  have hown_ne_in : D.owner t_in ≠ D.owner h_in := by
    have hne := ((localIsMacro_iff G T D e_in).mp hm_in.1).1
    rcases hst_in with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne; exact Ne.symm hne
  have hint_in := D.intercell_bounds hmst' hst_in hown_ne_in
  have hpt_pz_hin : PivotTreeReachable D leW (D.owner h_in) pz :=
    dirWalk_owners_pivotTreeReachable G T hmst D hle0 hdown q_in hqin_le
  have hpt_tin_hin : PivotTreeReachable D leW (D.owner t_in) (D.owner h_in) :=
    (pivotTreeReachable_iff_sigma D hle0 hdown (D.owner_mem_A _) (D.owner_mem_A _)).mpr
      (hdown hint_in.2.2 hwe_in_le)
  have hpt_pz_tin : PivotTreeReachable D leW pz (D.owner t_in) :=
    Relation.ReflTransGen.trans (pivotTreeReachable_symm D hpt_pz_hin) (pivotTreeReachable_symm D hpt_tin_hin)
  have h1_piv : DirThresholdReach G T D leW (P.outNativeState pz) (P.outNativeState (D.owner t_in)) :=
    (pivotTreeReachable_dirThresholdSCC G T hmst D hle0 hdown hpt_pz_tin).1
  obtain ⟨q_climb, _, hqc_max⟩ := owner_tree_climb G T D t_in
  have h1_climb : DirThresholdReach G T D leW (P.outNativeState (D.owner t_in)) (P.outNativeState t_in) :=
    ⟨q_climb, hdown (hqc_max.trans hint_in.1) hwe_in_le⟩
  have h1_mac : DirThresholdReach G T D leW (P.outNativeState t_in) (P.inNativeState h_in) := by
    have harc : P.HasArc (P.outNativeState t_in) (P.inNativeState h_in) (.macroReset e_in) :=
      ⟨hm_in.1, hst_in, rfl⟩
    exact ⟨.cons (.macroReset e_in) harc (.nil (P.inNativeState h_in)), by
      simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen]
      rw [max_eq_left (G'.w_nonneg e_in)]; exact hwe_in_le⟩
  have h1_rad : DirThresholdReach G T D leW (P.inNativeState h_in) z := ⟨q_in, hqin_le⟩
  have h_pz_to_z : DirThresholdReach G T D leW (P.outNativeState pz) z :=
    dirThresholdReach_trans G T D h1_piv
      (dirThresholdReach_trans G T D h1_climb (dirThresholdReach_trans G T D h1_mac h1_rad))
  -- 2. Return direction `z → (pz, outNative)`:
  obtain ⟨h_out, hst_out⟩ : ∃ h_out : Fin G'.n, G'.toMultigraph.EdgeStep (P.statePhys y_out) h_out e_out := by
    rcases hm_out.2 with h1 | h2
    · exact ⟨G'.v e_out, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨G'.u e_out, Or.inr ⟨rfl, h2⟩⟩
  have hown_ne_out : D.owner (P.statePhys y_out) ≠ D.owner h_out := by
    have hne := ((localIsMacro_iff G T D e_out).mp hm_out.1).1
    rcases hst_out with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hne
    · rw [← h1, ← h2]; exact Ne.symm hne
  have hint_out := D.intercell_bounds hmst' hst_out hown_ne_out
  have hpt_pz_yout : PivotTreeReachable D leW pz (D.owner (P.statePhys y_out)) :=
    dirWalk_owners_pivotTreeReachable G T hmst D hle0 hdown q_out hqout_le
  have hpt_yout_hout : PivotTreeReachable D leW (D.owner (P.statePhys y_out)) (D.owner h_out) :=
    (pivotTreeReachable_iff_sigma D hle0 hdown (D.owner_mem_A _) (D.owner_mem_A _)).mpr
      (hdown hint_out.2.2 hwe_out_le)
  have hpt_hout_pz : PivotTreeReachable D leW (D.owner h_out) pz :=
    pivotTreeReachable_symm D (Relation.ReflTransGen.trans hpt_pz_yout hpt_yout_hout)
  have h2_rad : DirThresholdReach G T D leW z y_out := ⟨q_out, hqout_le⟩
  have h2_mac : DirThresholdReach G T D leW y_out (P.inNativeState h_out) := by
    have harc : P.HasArc y_out (P.inNativeState h_out) (.macroReset e_out) :=
      ⟨hm_out.1, hst_out, rfl⟩
    exact ⟨.cons (.macroReset e_out) harc (.nil (P.inNativeState h_out)), by
      simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen]
      rw [max_eq_left (G'.w_nonneg e_out)]; exact hwe_out_le⟩
  obtain ⟨q_desc, _, hqd_max⟩ := owner_tree_descend G T D h_out
  have h2_desc : DirThresholdReach G T D leW (P.inNativeState h_out) (P.inNativeState (D.owner h_out)) :=
    ⟨q_desc, hdown (hqd_max.trans hint_out.2.1) hwe_out_le⟩
  have h2_sw : DirThresholdReach G T D leW (P.inNativeState (D.owner h_out)) (P.outNativeState (D.owner h_out)) := by
    have harc : P.HasArc (P.inNativeState (D.owner h_out)) (P.outNativeState (D.owner h_out)) .phaseSwitch :=
      ⟨rfl, rfl, rfl⟩
    exact ⟨.cons .phaseSwitch harc (.nil (P.outNativeState (D.owner h_out))), by
      simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen, max_self]; exact hle0⟩
  have h2_piv : DirThresholdReach G T D leW (P.outNativeState (D.owner h_out)) (P.outNativeState pz) :=
    (pivotTreeReachable_dirThresholdSCC G T hmst D hle0 hdown hpt_hout_pz).1
  have h_z_to_pz : DirThresholdReach G T D leW z (P.outNativeState pz) :=
    dirThresholdReach_trans G T D h2_rad
      (dirThresholdReach_trans G T D h2_mac
        (dirThresholdReach_trans G T D h2_desc (dirThresholdReach_trans G T D h2_sw h2_piv)))
  exact ⟨h_z_to_pz, h_pz_to_z⟩

private theorem blockMST_walk_joinConnected
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (B : Fin (localRadialParams G T D).numBlocks)
    {i j : Fin (blockMultigraph (localRadialParams G T D) B).n}
    (w : (blockMultigraph (localRadialParams G T D) B).Walk i j)
    (hw : WalkUsesOnly (blockMST (localRadialParams G T D) B).edges w)
    (hle : leW w.maxEdge) :
    JoinConnected G T D leW
      (blockStateEquiv (localRadialParams G T D) B i).1
      (blockStateEquiv (localRadialParams G T D) B j).1 := by
  induction w with
  | nil _ => exact Relation.ReflTransGen.refl
  | cons e hstep rest ih =>
    rename_i i₀ j₀ k₀
    have hstep_j : JoinEdge G T D leW
        (.inl (blockStateEquiv (localRadialParams G T D) B i₀).1)
        (.inl (blockStateEquiv (localRadialParams G T D) B j₀).1) := by
      refine ⟨(blockMultigraph (localRadialParams G T D) B).w e,
        ⟨B, e, hw.1, rfl, ?_⟩, hdown (le_max_left _ _) hle⟩
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact Relation.ReflTransGen.head hstep_j (ih hw.2 (hdown (le_max_right _ _) hle))

/-- **Lemma 5.9 (`lem:join`, unified for both `≤ W` and `< W`)**:
For any downward-closed threshold predicate `leW : ℝ → Prop` with `leW 0`, two state vertices
`z₁, z₂` belong to the same undirected connected component of the threshold join graph
(retaining block MST edges, state-to-owner joins at `theta`, and pivot corridor edges satisfying `leW`)
IF AND ONLY IF they belong to the same strongly connected component of the directed local state
graph on arcs of length satisfying `leW`! -/
theorem threshold_join_iff_scc (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (z₁ z₂ : StateVertex (localRadialParams G T D)) :
    JoinConnected G T D leW z₁ z₂ ↔ DirThresholdSCC G T D leW z₁ z₂ := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  let P := localRadialParams G T D
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  constructor
  · -- Direction 1: `JoinConnected → DirThresholdSCC`.
    -- Map every `JoinVertex` to a representative state: `inl z ↦ z`, `inr p ↦ (p.1, outNative)`!
    let rep : JoinVertex G T D → StateVertex P
      | .inl z => z
      | .inr p => P.outNativeState p.1
    have hstep_scc : ∀ a b : JoinVertex G T D, JoinEdge G T D leW a b →
        DirThresholdSCC G T D leW (rep a) (rep b) := by
      intro a b hab
      cases a with
      | inl x =>
        cases b with
        | inl y =>
          obtain ⟨w, hbm, hlw⟩ := hab
          obtain ⟨e, harc, hwe⟩ := hasArc_of_isBlockMSTEdge P hbm
          have h1 : DirThresholdReach G T D leW x y :=
            ⟨.cons (.intrastate e) harc (.nil y), by
              simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen]
              rw [max_eq_left (G'.w_nonneg e), hwe]; exact hlw⟩
          have h2 : DirThresholdReach G T D leW y x :=
            ⟨.cons (.intrastate e) (P.hasArc_intrastate_symm harc) (.nil x), by
              simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen]
              rw [max_eq_left (G'.w_nonneg e), hwe]; exact hlw⟩
          exact ⟨h1, h2⟩
        | inr p =>
          obtain ⟨hown, th, hth, hlw⟩ := hab
          have hs := theta_leW_dirThresholdSCC G T hmst D hle0 hdown hth hlw
          simpa [rep, hown] using hs
      | inr p =>
        cases b with
        | inl z =>
          obtain ⟨hown, th, hth, hlw⟩ := hab
          have hs := theta_leW_dirThresholdSCC G T hmst D hle0 hdown hth hlw
          exact dirThresholdSCC_symm G T D (by simpa [rep, hown] using hs)
        | inr q =>
          exact (corridorStep_dirThresholdSCC G T hmst D hle0 hdown hab).1
    intro hconn
    have hgen : ∀ a b : JoinVertex G T D, Relation.ReflTransGen (JoinEdge G T D leW) a b →
        DirThresholdSCC G T D leW (rep a) (rep b) := by
      intro a b h
      induction h with
      | refl => exact dirThresholdSCC_refl G T D hle0 _
      | @tail c d _ hstep ih => exact dirThresholdSCC_trans G T D ih (hstep_scc c d hstep)
    exact hgen (.inl z₁) (.inl z₂) hconn
  · -- Direction 2: `DirThresholdSCC → JoinConnected`.
    rintro ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    -- Combine into closed directed walk `c := p₁.append p₂` from `z₁` through `z₂` back to `z₁`:
    let c := p₁.append p₂
    have hc_le : leW c.maxArcLen := by
      rw [RadialParams.StateWalk.maxArcLen_append]
      rcases le_total p₁.maxArcLen p₂.maxArcLen with h | h
      · rw [max_eq_right h]; exact hp₂
      · rw [max_eq_left h]; exact hp₁
    by_cases hmf : c.isMacroFree
    · -- Case A: `c` uses NO macro arc → `p₁` and `p₂` are macro-free, so `z₁` and `z₂` lie in
      -- the SAME block `B`, and `p₁` uses ONLY intrastate arcs of `B`!
      have ⟨hmf₁, hmf₂⟩ := (RadialParams.StateWalk.isMacroFree_append p₁ p₂).mp hmf
      -- Because `c : z₁ → z₁` is macro-free, `statePot z₁ = statePot z₂`!
      have hpot_eq : P.statePot z₁ = P.statePot z₂ := by
        rcases macroFree_walk_pot_le P p₁ hmf₁ with h1 | h1
        · exact h1
        · rcases macroFree_walk_pot_le P p₂ hmf₂ with h2 | h2
          · exfalso; rw [h2] at h1; exact lexLt_irrefl _ h1
          · exfalso; exact lexLt_irrefl _ (lexLt_trans h1 h2)
      -- Every intermediate vertex on `p₁` also has `statePot = P.statePot z₁`, so every arc of `p₁` is intrastate!
      have hintra_walk : ∀ {a b : StateVertex P} (w : P.StateWalk a b),
          w.isMacroFree → P.statePot a = P.statePot b →
          ∀ {B : Fin P.numBlocks} (ha : P.blockOf a = B) (hb : P.blockOf b = B),
            ∃ pw : (blockMultigraph P B).Walk
                ((blockStateEquiv P B).symm ⟨a, ha⟩)
                ((blockStateEquiv P B).symm ⟨b, hb⟩),
              pw.maxEdge ≤ w.maxArcLen := by
        intro a b w
        induction w with
        | nil a =>
          intro _ _ B ha hb
          exact ⟨.nil _, le_refl 0⟩
        | cons k harc rest ih =>
          rename_i a₀ b₀ c₀
          intro ⟨hnm, hrmf⟩ hpoteq B ha₀ hc₀
          -- `k` MUST be intrastate, else `statePot a₀ < statePot b₀ ≤ statePot c₀ = statePot a₀`!
          have hk_intra : k.isIntrastate = true := by
            by_contra hni
            have hlt1 := P.macroFree_nonIntrastate_pot_lt harc hnm (Bool.eq_false_iff.mpr hni)
            rcases macroFree_walk_pot_le P rest hrmf with heq2 | hlt2
            · rw [heq2, ← hpoteq] at hlt1; exact lexLt_irrefl _ hlt1
            · rw [← hpoteq] at hlt2; exact lexLt_irrefl _ (lexLt_trans hlt1 hlt2)
          cases k with
          | intrastate e =>
            have hpot_ab := P.intrastate_preserves_pot harc
            have hb₀ : P.blockOf b₀ = B :=
              ((P.blockOf_eq_iff b₀ a₀).mpr (Relation.ReflTransGen.single ⟨e, P.hasArc_intrastate_symm harc⟩)).trans ha₀
            obtain ⟨pw_rest, hpw_max⟩ := ih hrmf (hpot_ab.symm.trans hpoteq) hb₀ hc₀
            let ia := (blockStateEquiv P B).symm ⟨a₀, ha₀⟩
            let ib := (blockStateEquiv P B).symm ⟨b₀, hb₀⟩
            have hmem : (ia, ib, e) ∈ blockEdgeList P B := by
              classical
              apply (mem_blockEdgeList P B ia ib e).mpr
              simpa [ia, ib] using harc
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
            have hst_b : (blockMultigraph P B).EdgeStep ia ib ⟨idx, hidx⟩ := by
              left; change (blockEdgeList P B)[idx].1 = ia ∧ (blockEdgeList P B)[idx].2.1 = ib
              rw [heq]; exact ⟨rfl, rfl⟩
            have hw_idx : (blockMultigraph P B).w ⟨idx, hidx⟩ = G'.w e := by
              change G'.w (blockEdgeList P B)[idx].2.2 = G'.w e; rw [heq]
            refine ⟨.cons ⟨idx, hidx⟩ hst_b pw_rest, ?_⟩
            simp only [Multigraph.Walk.maxEdge, RadialParams.StateWalk.maxArcLen, RadialParams.arcLen, hw_idx]
            exact max_le_max_left _ hpw_max
          | _ => simp [ArcKind.isIntrastate] at hk_intra
      have hsame_blk : P.blockOf z₁ = P.blockOf z₂ :=
        (P.blockOf_eq_iff z₁ z₂).mpr (P.closed_macroFree_walk_intrastate c hmf p₁ hmf₁ hpot_eq)
      let B := P.blockOf z₁
      obtain ⟨pw, hpw_max⟩ := hintra_walk p₁ hmf₁ hpot_eq (B := B) rfl hsame_blk.symm
      -- By `mst_bottleneck_le` on `blockMST P B`, the unique `blockMST` path from `z₁` to `z₂` has
      -- bottleneck `≤ pw.maxEdge ≤ p₁.maxArcLen`, hence every edge on it satisfies `leW`!
      let S := blockMST P B
      have hbt_le : b_T S ((blockStateEquiv P B).symm ⟨z₁, rfl⟩)
          ((blockStateEquiv P B).symm ⟨z₂, hsame_blk.symm⟩) ≤ pw.maxEdge :=
        mst_bottleneck_le (blockMST_isMST P B) pw
      have htp_leW : leW (treePath S ((blockStateEquiv P B).symm ⟨z₁, rfl⟩)
          ((blockStateEquiv P B).symm ⟨z₂, hsame_blk.symm⟩)).maxEdge :=
        hdown (hbt_le.trans hpw_max) hp₁
      have hres := blockMST_walk_joinConnected G T D hdown B
        (treePath S ((blockStateEquiv P B).symm ⟨z₁, rfl⟩)
          ((blockStateEquiv P B).symm ⟨z₂, hsame_blk.symm⟩))
        (treePath_usesOnly S _ _) htp_leW
      have hz1_eq : (blockStateEquiv (localRadialParams G T D) B
          ((blockStateEquiv P B).symm ⟨z₁, rfl⟩)).1 = z₁ := by
        change (blockStateEquiv P B ((blockStateEquiv P B).symm ⟨z₁, rfl⟩)).1 = z₁
        rw [Equiv.apply_symm_apply]
      have hz2_eq : (blockStateEquiv (localRadialParams G T D) B
          ((blockStateEquiv P B).symm ⟨z₂, hsame_blk.symm⟩)).1 = z₂ := by
        change (blockStateEquiv P B ((blockStateEquiv P B).symm ⟨z₂, hsame_blk.symm⟩)).1 = z₂
        rw [Equiv.apply_symm_apply]
      rw [hz1_eq, hz2_eq] at hres
      exact hres
    · -- Case B: `c` uses AT LEAST ONE macro arc!
      -- Helper: if a closed walk `w : z → z` is NOT macro-free and satisfies `leW w.maxArcLen`,
      -- then `∃ th : ℝ, theta P z = th ∧ leW th`!
      have htheta_of_closed : ∀ (z : StateVertex P) (w : P.StateWalk z z),
          ¬ w.isMacroFree → leW w.maxArcLen →
          ∃ th : ℝ, theta P z = (th : WithTop ℝ) ∧ leW th := by
        intro z w hnotmf hle_w
        -- Split `w` at its FIRST macro arc (witnessing `O_star`) and at its LAST macro arc (witnessing `I_star`)!
        have hfirst_mac : ∀ {a b : StateVertex P} (q : P.StateWalk a b), ¬ q.isMacroFree →
            ∃ (y : StateVertex P) (e : Fin G'.m) (pre : P.StateWalk a y),
              pre.isMacroFree ∧ IsMacroEndpoint P e (P.statePhys y) ∧
              max (G'.w e) pre.maxArcLen ≤ q.maxArcLen := by
          intro a b q
          induction q with
          | nil _ => intro h; exact absurd trivial h
          | cons k harc rest ih =>
            rename_i a₀ b₀ c₀
            intro hnm
            cases k with
            | macroReset e =>
              have hme : IsMacroEndpoint P e (P.statePhys a₀) := by
                refine ⟨harc.1, ?_⟩
                rcases harc.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
              refine ⟨a₀, e, .nil a₀, trivial, hme, ?_⟩
              simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen,
                max_eq_left (G'.w_nonneg e)]
              exact le_max_left _ _
            | intrastate f | nearTransfer f | farTransfer f | pivotRadial f | phaseSwitch =>
              have hnot_rest : ¬ rest.isMacroFree := fun hr => hnm ⟨rfl, hr⟩
              obtain ⟨y, e, pre, hpre_mf, hme, hmax_le⟩ := ih hnot_rest
              refine ⟨y, e, .cons _ harc pre, ⟨rfl, hpre_mf⟩, hme, ?_⟩
              simp only [RadialParams.StateWalk.maxArcLen]
              have h1 : G'.w e ≤ rest.maxArcLen := le_trans (le_max_left _ _) hmax_le
              have h2 : pre.maxArcLen ≤ rest.maxArcLen := le_trans (le_max_right _ _) hmax_le
              exact max_le (le_trans h1 (le_max_right _ _)) (max_le_max_left _ h2)
        have hlast_mac : ∀ {a b : StateVertex P} (q : P.StateWalk a b), ¬ q.isMacroFree →
            ∃ (h : Fin G'.n) (e : Fin G'.m) (suf : P.StateWalk (P.inNativeState h) b),
              suf.isMacroFree ∧ IsMacroEndpoint P e h ∧
              max (G'.w e) suf.maxArcLen ≤ q.maxArcLen := by
          have hrec_mf : ∀ {u v w₀ : StateVertex P} (heq : u = v) (q : P.StateWalk u w₀),
              q.isMacroFree → (heq ▸ q : P.StateWalk v w₀).isMacroFree := by
            rintro u _ w₀ rfl q h; exact h
          have hrec_max : ∀ {u v w₀ : StateVertex P} (heq : u = v) (q : P.StateWalk u w₀),
              (heq ▸ q : P.StateWalk v w₀).maxArcLen = q.maxArcLen := by
            rintro u _ w₀ rfl q; rfl
          intro a b q
          induction q with
          | nil _ => intro h; exact absurd trivial h
          | cons k harc rest ih =>
            rename_i a₀ b₀ c₀
            intro hnm
            by_cases hrmf : rest.isMacroFree
            · cases k with
              | macroReset e =>
                have hb₀_eq : b₀ = P.inNativeState (P.statePhys b₀) :=
                  Subtype.ext (Prod.ext rfl harc.2.2)
                have hme : IsMacroEndpoint P e (P.statePhys b₀) := by
                  refine ⟨harc.1, ?_⟩
                  rcases harc.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
                refine ⟨P.statePhys b₀, e, hb₀_eq ▸ rest, hrec_mf hb₀_eq rest hrmf, hme, ?_⟩
                simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen, hrec_max hb₀_eq rest]
                exact le_refl _
              | intrastate _ | nearTransfer _ | farTransfer _ | pivotRadial _ | phaseSwitch =>
                exact absurd ⟨rfl, hrmf⟩ hnm
            · obtain ⟨h, e, suf, hsuf_mf, hme, hmax_le⟩ := ih hrmf
              exact ⟨h, e, suf, hsuf_mf, hme, hmax_le.trans (le_max_right _ _)⟩
        obtain ⟨y, e_out, pre, hpre_mf, hm_out, hmax_out⟩ := hfirst_mac w hnotmf
        obtain ⟨h, e_in, suf, hsuf_mf, hm_in, hmax_in⟩ := hlast_mac w hnotmf
        have hI_le : I_star P z ≤ (w.maxArcLen : WithTop ℝ) :=
          (I_star_le_of_walk P hm_in suf hsuf_mf).trans (WithTop.coe_le_coe.mpr hmax_in)
        have hO_le : O_star P z ≤ (w.maxArcLen : WithTop ℝ) :=
          (O_star_le_of_walk P hm_out pre hpre_mf).trans (WithTop.coe_le_coe.mpr hmax_out)
        have hth_le : theta P z ≤ (w.maxArcLen : WithTop ℝ) := max_le hI_le hO_le
        obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp
          (ne_of_lt (lt_of_le_of_lt hth_le (WithTop.coe_lt_top _)))
        exact ⟨th, hth.symm, hdown (WithTop.coe_le_coe.mp (hth ▸ hth_le)) hle_w⟩
      -- Both `z₁` (via `c = p₁ ++ p₂`) and `z₂` (via `c' = p₂ ++ p₁`) have finite `theta` satisfying `leW`!
      have hc'_nmf : ¬ (p₂.append p₁).isMacroFree := fun h => by
        rw [RadialParams.StateWalk.isMacroFree_append] at h
        exact hmf ((RadialParams.StateWalk.isMacroFree_append p₁ p₂).mpr ⟨h.2, h.1⟩)
      have hc'_le : leW (p₂.append p₁).maxArcLen := by
        rw [RadialParams.StateWalk.maxArcLen_append]
        rcases le_total p₂.maxArcLen p₁.maxArcLen with h | h
        · rw [max_eq_right h]; exact hp₁
        · rw [max_eq_left h]; exact hp₂
      obtain ⟨th₁, hth₁, hle₁⟩ := htheta_of_closed z₁ c hmf hc_le
      obtain ⟨th₂, hth₂, hle₂⟩ := htheta_of_closed z₂ (p₂.append p₁) hc'_nmf hc'_le
      -- Connect `inl z₁` → `inr (owner z₁)` → ... → `inr (owner z₂)` → `inl z₂`!
      let p₁_own : { p : Fin G'.n // p ∈ D.A } := ⟨D.owner (P.statePhys z₁), D.owner_mem_A _⟩
      let p₂_own : { p : Fin G'.n // p ∈ D.A } := ⟨D.owner (P.statePhys z₂), D.owner_mem_A _⟩
      have hjoin₁ : JoinEdge G T D leW (.inl z₁) (.inr p₁_own) := ⟨rfl, th₁, hth₁, hle₁⟩
      have hjoin₂ : JoinEdge G T D leW (.inr p₂_own) (.inl z₂) := ⟨rfl, th₂, hth₂, hle₂⟩
      have hpiv_r : PivotTreeReachable D leW p₁_own.1 p₂_own.1 :=
        dirWalk_owners_pivotTreeReachable G T hmst D hle0 hdown p₁ hp₁
      -- Lift `PivotTreeReachable D leW` to `ReflTransGen (JoinEdge G T D leW)` on `inr`:
      have hlift_piv : ∀ (a b : Fin G'.n), PivotTreeReachable D leW a b →
          ∀ (ha : a ∈ D.A) (hb : b ∈ D.A),
            Relation.ReflTransGen (JoinEdge G T D leW) (.inr ⟨a, ha⟩) (.inr ⟨b, hb⟩) := by
        intro a b hab
        induction hab with
        | refl => intro ha hb; exact Relation.ReflTransGen.refl
        | @tail r s _ hstep ih =>
          intro ha hs
          have hr : r ∈ D.A := by
            obtain ⟨e, he_cut, _, hor⟩ := hstep
            rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> exact D.owner_mem_A _
          exact Relation.ReflTransGen.tail (ih ha hr) hstep
      exact Relation.ReflTransGen.head hjoin₁
        (Relation.ReflTransGen.tail (hlift_piv _ _ hpiv_r p₁_own.2 p₂_own.2) hjoin₂)

/-- **Lemma 5.9 (`lem:join`, non-strict threshold `≤ W`)**. -/
theorem threshold_join_le_iff_scc (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {W : ℝ} (hW : 0 < W) (z₁ z₂ : StateVertex (localRadialParams G T D)) :
    JoinConnected G T D (· ≤ W) z₁ z₂ ↔ DirThresholdSCC G T D (· ≤ W) z₁ z₂ :=
  threshold_join_iff_scc G T hmst D (leW := (· ≤ W)) (le_of_lt hW) (fun hac hc => hac.trans hc) z₁ z₂

/-- **Lemma 5.9 (`lem:join`, strict threshold `< W`)**. -/
theorem threshold_join_lt_iff_scc (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {W : ℝ} (hW : 0 < W) (z₁ z₂ : StateVertex (localRadialParams G T D)) :
    JoinConnected G T D (· < W) z₁ z₂ ↔ DirThresholdSCC G T D (· < W) z₁ z₂ :=
  threshold_join_iff_scc G T hmst D (leW := (· < W)) hW (fun hac hc => lt_of_le_of_lt hac hc) z₁ z₂

/-! ## Section 6: Constructive Threshold Data Computation in `Comp` (`O(m + N * tau N)`) -/

/-- Bundled threshold-component data for the local radial state graph:
`I_0, O_0, B_0, I_*, O_*, theta`, and block MSTs. -/
structure ThresholdData (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) where
  I0 : StateVertex (localRadialParams G T D) → WithTop ℝ
  O0 : StateVertex (localRadialParams G T D) → WithTop ℝ
  B0 : StateVertex (localRadialParams G T D) → WithTop ℝ
  Istar : StateVertex (localRadialParams G T D) → WithTop ℝ
  Ostar : StateVertex (localRadialParams G T D) → WithTop ℝ
  th : StateVertex (localRadialParams G T D) → WithTop ℝ
  blockEdgeBuckets : Fin (localRadialParams G T D).numBlocks →
    List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) ×
      Fin (reducedGraph G T).m)
  blockEdgeBuckets_eq : blockEdgeBuckets =
    SSSP.Outer.bucketIntrastateEdges (localRadialParams G T D)
      (SSSP.Outer.scanIntrastateEdges (localRadialParams G T D))
  blkMST : ∀ B : Fin (localRadialParams G T D).numBlocks,
    SpanningTree (blockMultigraph (localRadialParams G T D) B)
  I0_eq : I0 = I_0 (localRadialParams G T D)
  O0_eq : O0 = O_0 (localRadialParams G T D)
  B0_eq : B0 = B_0 (localRadialParams G T D)
  Istar_eq : Istar = I_star (localRadialParams G T D)
  Ostar_eq : Ostar = O_star (localRadialParams G T D)
  th_eq : th = theta (localRadialParams G T D)
  blkMST_isMST : ∀ B, (blkMST B).IsMST

/-- Helper: `tau (4 * N) ≤ 2 * tau N` for all `N`. -/
theorem tau_four_mul_le (N : ℕ) : tau (4 * N) ≤ 2 * tau N := by
  have h1 : (4 * N : ℝ) + 16 ≤ ((N : ℝ) + 16) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hposN : (0 : ℝ) < (N : ℝ) + 16 := by positivity
  have hlog1 : Real.logb 2 ((4 * N : ℝ) + 16) ≤ 2 * Real.logb 2 ((N : ℝ) + 16) := by
    calc Real.logb 2 ((4 * N : ℝ) + 16)
        ≤ Real.logb 2 (((N : ℝ) + 16) ^ (2 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 2 * Real.logb 2 ((N : ℝ) + 16) := by rw [Real.logb_pow]; norm_num
  have h4 := logb_two_ge_four N
  have hpos1 : 0 < Real.logb 2 ((4 * N : ℝ) + 16) := by
    have := logb_two_ge_four (4 * N); push_cast at this; linarith
  have hlog2 : Real.logb 2 (Real.logb 2 ((4 * N : ℝ) + 16)) ≤
      1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 16)) := by
    calc Real.logb 2 (Real.logb 2 ((4 * N : ℝ) + 16))
        ≤ Real.logb 2 (2 * Real.logb 2 ((N : ℝ) + 16)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos1 hlog1
      _ = 1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 16)) := by
          rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have h2 := logb_logb_two_ge_two N
  have hpos2 : 0 < Real.logb 2 (Real.logb 2 ((4 * N : ℝ) + 16)) := by
    have := logb_logb_two_ge_two (4 * N); push_cast at this; linarith
  have hlog3 : Real.logb 2 (Real.logb 2 (Real.logb 2 ((4 * N : ℝ) + 16))) ≤
      1 + Real.logb 2 (Real.logb 2 (Real.logb 2 ((N : ℝ) + 16))) := by
    calc Real.logb 2 (Real.logb 2 (Real.logb 2 ((4 * N : ℝ) + 16)))
        ≤ Real.logb 2 (2 * Real.logb 2 (Real.logb 2 ((N : ℝ) + 16))) :=
          Real.logb_le_logb_of_le (by norm_num) hpos2 (by linarith)
      _ = 1 + Real.logb 2 (Real.logb 2 (Real.logb 2 ((N : ℝ) + 16))) := by
          rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have htau2 := tau_ge_two N
  unfold tau at htau2 ⊢
  push_cast at hlog3 ⊢
  linarith

end Lemma5_9

end SSSP.Local
