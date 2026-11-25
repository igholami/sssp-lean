import SSSP.Outer.BottleneckDefinitions
import SSSP.Outer.OuterBottleneckConstruction
import SSSP.Outer.BlockMSTConstruction
import SSSP.Outer.PrunedEdgeConstruction
import SSSP.Outer.OuterStarValues

/-!
# Outer Bottleneck Propagation and Threshold Components (Section 8.1: Lemmas 8.2–8.3)

Formalizes:
1. **Lemma 8.2 (`lem:outer-bottleneck`)**: defines `augI_0, augO_0, augB_0` and
   `augI_star, augO_star, augTheta`, proving `augB_0 z < ⊤ ↔ augTheta z < ⊤`,
   `D.r (augPhys z) ≤ th`, and `b0 ≤ th ≤ 4 * 16^2 * D.h * b0` (`outer_bottleneck`).
2. **Lemma 8.3 (`lem:support`)**: proves exact equivalence between undirected connected
   components of the outer threshold join graph (block MST edges, state-to-owner joins at
   `augTheta`, and pivot corridor edges) and directed strongly connected components of the
   augmented outer state graph at any threshold `W > 0` (`outer_threshold_join_le_iff_scc`,
   `outer_threshold_join_lt_iff_scc`, `outerStateGraph_scc_iff_join`), plus constructive
   `buildOuterStateGraphAndThreshold` in `Comp` costing `O(m + N * tau N)` ops.
-/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 4: `I_0, O_0, B_0, I_*, O_*, theta` & Lemma 8.2 (`lem:outer-bottleneck`) -/



/-! ## Section 5: Lemma 8.3 (`lem:support`) & Constructive `buildOuterStateGraphAndThreshold` -/

section OuterSupport

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

/-- Vertices of the outer threshold join graph: augmented outer states plus one auxiliary vertex
per pivot in `D.A`. -/
abbrev OuterJoinVertex (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) :=
  AugState D cert hmst ⊕ { p : Fin G.n // p ∈ D.A }

/-- Undirected edges of the outer threshold join graph at monotone threshold predicate
`leW : ℝ → Prop`:
1. Ordinary block MST edges with weight satisfying `leW`.
2. State-to-owner-auxiliary joins at finite `augTheta z` satisfying `leW`.
3. Pivot corridor edges of `T_A` with weight satisfying `leW`. -/
def OuterJoinEdge (leW : ℝ → Prop) :
    OuterJoinVertex D cert hmst → OuterJoinVertex D cert hmst → Prop
  | .inl (.ord x), .inl (.ord y) =>
      ∃ w : ℝ, IsBlockMSTEdge (outerRadialParams D cert hmst) x y w ∧ leW w
  | .inl _, .inl _ => False
  | .inl z, .inr p =>
      D.owner (augPhys D cert hmst z) = p.1 ∧
      ∃ th : ℝ, augTheta D cert hmst z = (th : WithTop ℝ) ∧ leW th
  | .inr p, .inl z =>
      D.owner (augPhys D cert hmst z) = p.1 ∧
      ∃ th : ℝ, augTheta D cert hmst z = (th : WithTop ℝ) ∧ leW th
  | .inr p, .inr q => CorridorStep D leW p.1 q.1

theorem outerJoinEdge_symm {leW : ℝ → Prop} {a c : OuterJoinVertex D cert hmst}
    (h : OuterJoinEdge D cert hmst leW a c) :
    OuterJoinEdge D cert hmst leW c a := by
  cases a with
  | inl x =>
    cases c with
    | inl y =>
      cases x <;> cases y <;> simp only [OuterJoinEdge] at h ⊢
      obtain ⟨w, hbm, hlw⟩ := h
      exact ⟨w, isBlockMSTEdge_symm _ hbm, hlw⟩
    | inr p => simp only [OuterJoinEdge] at h ⊢; exact h
  | inr p =>
    cases c with
    | inl z => simp only [OuterJoinEdge] at h ⊢; exact h
    | inr q => exact corridorStep_symm D h

/-- Undirected connectivity between two augmented states in the outer threshold join graph. -/
def OuterJoinConnected (leW : ℝ → Prop) (x y : AugState D cert hmst) : Prop :=
  Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) (.inl x) (.inl y)

/-- Directed reachability in the augmented outer state graph using arcs satisfying `leW`. -/
def OuterDirThresholdReach (leW : ℝ → Prop) (x y : AugState D cert hmst) : Prop :=
  ∃ q : AugStateWalk D cert hmst x y, leW q.maxArcLen

/-- Directed strong connectivity (same SCC) at threshold `leW` in the augmented outer state graph. -/
def OuterDirThresholdSCC (leW : ℝ → Prop) (x y : AugState D cert hmst) : Prop :=
  OuterDirThresholdReach D cert hmst leW x y ∧ OuterDirThresholdReach D cert hmst leW y x

theorem outerDirThresholdReach_refl {leW : ℝ → Prop} (hle0 : leW 0) (x : AugState D cert hmst) :
    OuterDirThresholdReach D cert hmst leW x x := ⟨.nil x, hle0⟩

theorem outerDirThresholdReach_trans {leW : ℝ → Prop} {x y z : AugState D cert hmst}
    (h1 : OuterDirThresholdReach D cert hmst leW x y)
    (h2 : OuterDirThresholdReach D cert hmst leW y z) :
    OuterDirThresholdReach D cert hmst leW x z := by
  obtain ⟨q₁, hq₁⟩ := h1
  obtain ⟨q₂, hq₂⟩ := h2
  refine ⟨q₁.append q₂, ?_⟩
  rw [AugStateWalk.maxArcLen_append]
  rcases le_total q₁.maxArcLen q₂.maxArcLen with h | h
  · rw [max_eq_right h]; exact hq₂
  · rw [max_eq_left h]; exact hq₁

theorem outerDirThresholdSCC_refl {leW : ℝ → Prop} (hle0 : leW 0) (x : AugState D cert hmst) :
    OuterDirThresholdSCC D cert hmst leW x x :=
  ⟨outerDirThresholdReach_refl D cert hmst hle0 x, outerDirThresholdReach_refl D cert hmst hle0 x⟩

theorem outerDirThresholdSCC_symm {leW : ℝ → Prop} {x y : AugState D cert hmst}
    (h : OuterDirThresholdSCC D cert hmst leW x y) :
    OuterDirThresholdSCC D cert hmst leW y x := ⟨h.2, h.1⟩

theorem outerDirThresholdSCC_trans {leW : ℝ → Prop} {x y z : AugState D cert hmst}
    (h1 : OuterDirThresholdSCC D cert hmst leW x y)
    (h2 : OuterDirThresholdSCC D cert hmst leW y z) :
    OuterDirThresholdSCC D cert hmst leW x z :=
  ⟨outerDirThresholdReach_trans D cert hmst h1.1 h2.1,
   outerDirThresholdReach_trans D cert hmst h2.2 h1.2⟩

/-- **Outer Owner-Tree Climbing** via special `treeOut` states:
from `.ord (outNativeState (D.owner v))` to `.ord (outNativeState v)` with bottleneck `≤ D.r v`. -/
theorem outer_owner_tree_climb (v : Fin G.n) :
    let P := outerRadialParams D cert hmst
    ∃ q : AugStateWalk D cert hmst (.ord (P.outNativeState (D.owner v))) (.ord (P.outNativeState v)),
      q.isMacroFree ∧ q.maxArcLen ≤ D.r v := by
  let P := outerRadialParams D cert hmst
  have hclimb_tree : ∀ d (x : Fin G.n) (hx : x ∉ D.A), ownerDepth D x = d →
      ∃ q : AugStateWalk D cert hmst (.ord (P.outNativeState (D.owner x))) (.treeOut ⟨x, hx⟩),
        q.isMacroFree ∧ q.maxArcLen ≤ D.r x := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      exact absurd ((ownerDepth_eq_zero_iff D x).mp hd) hx
    | succ d ih =>
      intro x hx hd
      obtain ⟨_, _, hown_eq, hdep_eq, hw_le, hr_le⟩ := ownerParentEdge_spec D hx
      set u : Fin G.n := ownerParent D x hx
      let i := ownerParentPrunedEdge D cert hmst x hx
      have hwi_le : augArcLen D cert hmst (.treeOutStep i) ≤ D.r x := by
        simp only [augArcLen, i, ownerParentPrunedEdge_w]; exact hw_le
      by_cases hu : u ∉ D.A
      · obtain ⟨q_u, hq_u_mf, hq_u_max⟩ := ih u hu (by omega)
        have hstep : AugHasArc D cert hmst (.treeOut ⟨u, hu⟩) (.treeOut ⟨x, hx⟩) (.treeOutStep i) :=
          ⟨⟨x, hx⟩, rfl, rfl, Or.inl ⟨hu, rfl⟩⟩
        have hgoal : ∃ q : AugStateWalk D cert hmst (.ord (P.outNativeState (D.owner u))) (.treeOut ⟨x, hx⟩),
            q.isMacroFree ∧ q.maxArcLen ≤ D.r x := by
          refine ⟨q_u.append (.cons (.treeOutStep i) hstep (.nil _)),
            (AugStateWalk.isMacroFree_append _ _).mpr ⟨hq_u_mf, rfl, trivial⟩, ?_⟩
          simp only [AugStateWalk.maxArcLen_append, AugStateWalk.maxArcLen,
            max_eq_left (augArcLen_nonneg D cert hmst _)]
          exact max_le (hq_u_max.trans hr_le) hwi_le
        rwa [hown_eq] at hgoal
      · push Not at hu
        have hu_eq : D.owner x = u := by
          rw [← hown_eq, D.owner_self_of_mem_A u hu]
        have hstep : AugHasArc D cert hmst (.ord (P.outNativeState u)) (.treeOut ⟨x, hx⟩)
            (.treeOutStep i) := ⟨⟨x, hx⟩, rfl, rfl, Or.inr ⟨hu, rfl⟩⟩
        rw [hu_eq]
        refine ⟨.cons (.treeOutStep i) hstep (.nil _), ⟨rfl, trivial⟩, ?_⟩
        simp only [AugStateWalk.maxArcLen, max_eq_left (augArcLen_nonneg D cert hmst _)]
        exact hwi_le
  by_cases hv : v ∈ D.A
  · rw [D.owner_self_of_mem_A v hv]
    exact ⟨.nil _, trivial, D.r_nonneg v⟩
  · obtain ⟨qt, hqt_mf, hqt_max⟩ := hclimb_tree (ownerDepth D v) v hv rfl
    have hexit : AugHasArc D cert hmst (.treeOut ⟨v, hv⟩) (.ord (P.outNativeState v)) .exitTreeOut :=
      ⟨⟨v, hv⟩, rfl, rfl⟩
    refine ⟨qt.append (.cons .exitTreeOut hexit (.nil _)),
      (AugStateWalk.isMacroFree_append _ _).mpr ⟨hqt_mf, rfl, trivial⟩, ?_⟩
    simp only [AugStateWalk.maxArcLen_append, AugStateWalk.maxArcLen, augArcLen, max_self,
      max_eq_left qt.maxArcLen_nonneg]
    exact hqt_max

/-- **Outer Owner-Tree Descent** via special `treeIn` states:
from `.ord (inNativeState v)` to `.ord (inNativeState (D.owner v))` with bottleneck `≤ D.r v`. -/
theorem outer_owner_tree_descend (v : Fin G.n) :
    let P := outerRadialParams D cert hmst
    ∃ q : AugStateWalk D cert hmst (.ord (P.inNativeState v)) (.ord (P.inNativeState (D.owner v))),
      q.isMacroFree ∧ q.maxArcLen ≤ D.r v := by
  let P := outerRadialParams D cert hmst
  have hdesc_tree : ∀ d (x : Fin G.n) (hx : x ∉ D.A), ownerDepth D x = d →
      ∃ q : AugStateWalk D cert hmst (.treeIn ⟨x, hx⟩) (.ord (P.inNativeState (D.owner x))),
        q.isMacroFree ∧ q.maxArcLen ≤ D.r x := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      exact absurd ((ownerDepth_eq_zero_iff D x).mp hd) hx
    | succ d ih =>
      intro x hx hd
      obtain ⟨_, _, hown_eq, hdep_eq, hw_le, hr_le⟩ := ownerParentEdge_spec D hx
      set u : Fin G.n := ownerParent D x hx
      let i := ownerParentPrunedEdge D cert hmst x hx
      have hwi_le : augArcLen D cert hmst (.treeInStep i) ≤ D.r x := by
        simp only [augArcLen, i, ownerParentPrunedEdge_w]; exact hw_le
      by_cases hu : u ∉ D.A
      · obtain ⟨q_u, hq_u_mf, hq_u_max⟩ := ih u hu (by omega)
        have hstep : AugHasArc D cert hmst (.treeIn ⟨x, hx⟩) (.treeIn ⟨u, hu⟩) (.treeInStep i) :=
          ⟨⟨x, hx⟩, rfl, rfl, Or.inl ⟨hu, rfl⟩⟩
        have hgoal : ∃ q : AugStateWalk D cert hmst (.treeIn ⟨x, hx⟩) (.ord (P.inNativeState (D.owner u))),
            q.isMacroFree ∧ q.maxArcLen ≤ D.r x := by
          refine ⟨.cons (.treeInStep i) hstep q_u, ⟨rfl, hq_u_mf⟩, ?_⟩
          simp only [AugStateWalk.maxArcLen]
          exact max_le hwi_le (hq_u_max.trans hr_le)
        rwa [hown_eq] at hgoal
      · push Not at hu
        have hu_eq : D.owner x = u := by
          rw [← hown_eq, D.owner_self_of_mem_A u hu]
        have hstep : AugHasArc D cert hmst (.treeIn ⟨x, hx⟩) (.ord (P.inNativeState u))
            (.treeInStep i) := ⟨⟨x, hx⟩, rfl, rfl, Or.inr ⟨hu, rfl⟩⟩
        rw [hu_eq]
        refine ⟨.cons (.treeInStep i) hstep (.nil _), ⟨rfl, trivial⟩, ?_⟩
        simp only [AugStateWalk.maxArcLen, max_eq_left (augArcLen_nonneg D cert hmst _)]
        exact hwi_le
  by_cases hv : v ∈ D.A
  · rw [D.owner_self_of_mem_A v hv]
    exact ⟨.nil _, trivial, D.r_nonneg v⟩
  · obtain ⟨qt, hqt_mf, hqt_max⟩ := hdesc_tree (ownerDepth D v) v hv rfl
    have henter : AugHasArc D cert hmst (.ord (P.inNativeState v)) (.treeIn ⟨v, hv⟩) .enterTreeIn :=
      ⟨P.inNativeState v, ⟨v, hv⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨.cons .enterTreeIn henter qt, ⟨rfl, hqt_mf⟩, ?_⟩
    simp only [AugStateWalk.maxArcLen, augArcLen, max_eq_right qt.maxArcLen_nonneg]
    exact hqt_max

/-- Traversing a single corridor edge `e ∈ D.cutEdges` satisfying `leW` yields bidirectional
`leW`-walks connecting the pivot copies of its two endpoint pivots! -/
theorem outer_corridorStep_dirThresholdSCC {leW : ℝ → Prop}
    (_hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    {p q : Fin G.n} (hstep : CorridorStep D leW p q) :
    let P := outerRadialParams D cert hmst
    OuterDirThresholdSCC D cert hmst leW (.ord (P.outNativeState p)) (.ord (P.outNativeState q)) := by
  let G' := outerPrunedGraph D cert hmst
  let P := outerRadialParams D cert hmst
  obtain ⟨e, he_cut, hle_e, hor⟩ := hstep
  have he_mac : isOuterMacro D cert e = true := cutEdge_isOuterMacro D cert hmst he_cut
  have he_kept : e ∈ outerPrunedEdgeList D cert :=
    tree_edge_mem_outerPrunedEdgeList D cert hmst (D.cutEdges_sub he_cut)
  let i := outerPrunedEdgeIdx D cert e he_kept
  have hi_orig : outerPrunedOrigEdge D cert i = e := outerPrunedOrigEdge_idx D cert e he_kept
  have hi_mac : P.isMacro i = true := by change isOuterMacro D cert (outerPrunedOrigEdge D cert i) = true; rw [hi_orig]; exact he_mac
  have hwi : G'.w i = G.w e := by change G.w (outerPrunedOrigEdge D cert i) = G.w e; rw [hi_orig]
  obtain ⟨p₁, _, p₂, _, hp12, _, _, hor'⟩ := D.corridor_cut_spec e he_cut
  have hown_ne : D.owner (G.u e) ≠ D.owner (G.v e) := by
    rcases hor' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exact hp12; exact hp12.symm
  have hint := D.intercell_bounds hmst (Or.inl ⟨rfl, rfl⟩) hown_ne
  have hcross : ∀ (x y : Fin G.n), G.toMultigraph.EdgeStep x y e → D.r x ≤ G.w e → D.r y ≤ G.w e →
      OuterDirThresholdReach D cert hmst leW
        (.ord (P.outNativeState (D.owner x))) (.ord (P.outNativeState (D.owner y))) := by
    intro x y hst hrx hry
    obtain ⟨qc, _, hqc_max⟩ := outer_owner_tree_climb D cert hmst x
    obtain ⟨qd, _, hqd_max⟩ := outer_owner_tree_descend D cert hmst y
    have hst' : G'.toMultigraph.EdgeStep x y i := by
      change (G.u (outerPrunedOrigEdge D cert i) = x ∧ G.v (outerPrunedOrigEdge D cert i) = y) ∨
        (G.u (outerPrunedOrigEdge D cert i) = y ∧ G.v (outerPrunedOrigEdge D cert i) = x)
      rw [hi_orig]; exact hst
    have hmacro : AugHasArc D cert hmst (.ord (P.outNativeState x)) (.ord (P.inNativeState y))
        (.ord (.macroReset i)) :=
      ⟨P.outNativeState x, P.inNativeState y, rfl, rfl, ⟨hi_mac, hst', rfl⟩⟩
    have hsw : AugHasArc D cert hmst (.ord (P.inNativeState (D.owner y)))
        (.ord (P.outNativeState (D.owner y))) (.ord .phaseSwitch) :=
      ⟨P.inNativeState (D.owner y), P.outNativeState (D.owner y), rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
    refine ⟨qc.append (.cons (.ord (.macroReset i)) hmacro
        (qd.append (.cons (.ord .phaseSwitch) hsw (.nil _)))), ?_⟩
    rw [AugStateWalk.maxArcLen_append, AugStateWalk.maxArcLen, AugStateWalk.maxArcLen_append,
      AugStateWalk.maxArcLen, AugStateWalk.maxArcLen]
    change leW (max qc.maxArcLen (max (G'.w i) (max qd.maxArcLen (max (0 : ℝ) 0))))
    rw [max_self, max_eq_left qd.maxArcLen_nonneg, hwi]
    exact hdown (max_le (hqc_max.trans hrx) (max_le (le_refl _) (hqd_max.trans hry))) hle_e
  rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [← hu, ← hv]
    exact ⟨hcross (G.u e) (G.v e) (Or.inl ⟨rfl, rfl⟩) hint.1 hint.2.1,
           hcross (G.v e) (G.u e) (Or.inr ⟨rfl, rfl⟩) hint.2.1 hint.1⟩
  · rw [← hu, ← hv]
    exact ⟨hcross (G.v e) (G.u e) (Or.inr ⟨rfl, rfl⟩) hint.2.1 hint.1,
           hcross (G.u e) (G.v e) (Or.inl ⟨rfl, rfl⟩) hint.1 hint.2.1⟩

theorem outer_pivotTreeReachable_dirThresholdSCC {leW : ℝ → Prop}
    (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    {p q : Fin G.n} (hr : PivotTreeReachable D leW p q) :
    let P := outerRadialParams D cert hmst
    OuterDirThresholdSCC D cert hmst leW (.ord (P.outNativeState p)) (.ord (P.outNativeState q)) := by
  induction hr with
  | refl => exact outerDirThresholdSCC_refl D cert hmst hle0 _
  | tail _ hstep ih =>
    exact outerDirThresholdSCC_trans D cert hmst ih
      (outer_corridorStep_dirThresholdSCC D cert hmst hle0 hdown hstep)

/-- Along any augmented state walk of bottleneck satisfying `leW`, the owner pivots of the
endpoints are connected in the pivot tree `T_A` at threshold `leW`. -/
theorem outer_dirWalk_owners_pivotTreeReachable {leW : ℝ → Prop}
    (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y) (hle : leW q.maxArcLen) :
    PivotTreeReachable D leW (D.owner (augPhys D cert hmst x)) (D.owner (augPhys D cert hmst y)) := by
  induction q with
  | nil _ => exact Relation.ReflTransGen.refl
  | cons k harc rest ih =>
    have hk_le : leW (augArcLen D cert hmst k) := hdown (le_max_left _ _) hle
    have hrest := ih (hdown (le_max_right _ _) hle)
    refine Relation.ReflTransGen.trans ?_ hrest
    cases k with
    | enterTreeIn =>
      obtain ⟨ox, v, rfl, rfl, hp, _⟩ := harc
      change PivotTreeReachable D leW (D.owner ((outerRadialParams D cert hmst).statePhys ox)) (D.owner v.1)
      rw [hp]; exact Relation.ReflTransGen.refl
    | exitTreeOut =>
      obtain ⟨v, rfl, rfl⟩ := harc
      exact Relation.ReflTransGen.refl
    | treeInStep i =>
      obtain ⟨v, rfl, rfl, hor⟩ := harc
      have hown := (ownerParentEdge_spec D v.2).2.2.1
      rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
      · change PivotTreeReachable D leW (D.owner v.1) (D.owner (ownerParent D v.1 v.2))
        rw [hown]; exact Relation.ReflTransGen.refl
      · change PivotTreeReachable D leW (D.owner v.1) (D.owner (ownerParent D v.1 v.2))
        rw [hown]; exact Relation.ReflTransGen.refl
    | treeOutStep i =>
      obtain ⟨v, rfl, rfl, hor⟩ := harc
      have hown := (ownerParentEdge_spec D v.2).2.2.1
      rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
      · change PivotTreeReachable D leW (D.owner (ownerParent D v.1 v.2)) (D.owner v.1)
        rw [hown]; exact Relation.ReflTransGen.refl
      · change PivotTreeReachable D leW (D.owner (ownerParent D v.1 v.2)) (D.owner v.1)
        rw [hown]; exact Relation.ReflTransGen.refl
    | ord k' =>
      obtain ⟨ox, oy, rfl, rfl, hk'⟩ := harc
      cases k' with
      | phaseSwitch =>
        change PivotTreeReachable D leW
          (D.owner ((outerRadialParams D cert hmst).statePhys ox))
          (D.owner ((outerRadialParams D cert hmst).statePhys oy))
        rw [hk'.1]; exact Relation.ReflTransGen.refl
      | intrastate i | nearTransfer i | farTransfer i | pivotRadial i | macroReset i =>
        have hst : G.toMultigraph.EdgeStep ((outerRadialParams D cert hmst).statePhys ox)
            ((outerRadialParams D cert hmst).statePhys oy) (outerPrunedOrigEdge D cert i) := hk'.2.1
        by_cases hsame : D.owner ((outerRadialParams D cert hmst).statePhys ox) =
            D.owner ((outerRadialParams D cert hmst).statePhys oy)
        · change PivotTreeReachable D leW
            (D.owner ((outerRadialParams D cert hmst).statePhys ox))
            (D.owner ((outerRadialParams D cert hmst).statePhys oy))
          rw [hsame]; exact Relation.ReflTransGen.refl
        · have hsig_le := (D.intercell_bounds hmst hst hsame).2.2
          exact (pivotTreeReachable_iff_sigma D hle0 hdown (D.owner_mem_A _) (D.owner_mem_A _)).mpr
            (hdown hsig_le hk_le)

/-- **Core Membership Equivalence**: If `augTheta z = th` with `leW th`, then `z` is in the SAME
directed `leW`-SCC as `.ord (outNativeState (D.owner (augPhys z)))`. -/
theorem outer_theta_leW_dirThresholdSCC {leW : ℝ → Prop}
    (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    {z : AugState D cert hmst} {th : ℝ}
    (hth : augTheta D cert hmst z = (th : WithTop ℝ)) (hle : leW th) :
    OuterDirThresholdSCC D cert hmst leW z
      (.ord ((outerRadialParams D cert hmst).outNativeState (D.owner (augPhys D cert hmst z)))) := by
  let G' := outerPrunedGraph D cert hmst
  let P := outerRadialParams D cert hmst
  let pz := D.owner (augPhys D cert hmst z)
  have hI_le : augI_star D cert hmst z ≤ (th : WithTop ℝ) := hth ▸ le_max_left _ _
  have hO_le : augO_star D cert hmst z ≤ (th : WithTop ℝ) := hth ▸ le_max_right _ _
  obtain ⟨di, hdi⟩ :=
    WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI_le (WithTop.coe_lt_top th)))
  obtain ⟨do_, hdo⟩ :=
    WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hO_le (WithTop.coe_lt_top th)))
  have hdi_le : leW di := hdown (WithTop.coe_le_coe.mp (hdi ▸ hI_le)) hle
  have hdo_le : leW do_ := hdown (WithTop.coe_le_coe.mp (hdo ▸ hO_le)) hle
  obtain ⟨e_in, h_in, q_in, hm_in, _, hmax_in⟩ := augI_star_attained D cert hmst hdi.symm
  obtain ⟨e_out, y_out, q_out, hm_out, _, hmax_out⟩ := augO_star_attained D cert hmst hdo.symm
  have hwe_in_le : leW (G'.w e_in) := hdown (hmax_in ▸ le_max_left _ _) hdi_le
  have hqin_le : leW q_in.maxArcLen := hdown (hmax_in ▸ le_max_right _ _) hdi_le
  have hwe_out_le : leW (G'.w e_out) := hdown (hmax_out ▸ le_max_left _ _) hdo_le
  have hqout_le : leW q_out.maxArcLen := hdown (hmax_out ▸ le_max_right _ _) hdo_le
  -- 1. Forward direction `.ord (pz, outNative) → z`:
  obtain ⟨t_in, hst_in⟩ : ∃ t_in : Fin G.n, G'.toMultigraph.EdgeStep t_in h_in e_in := by
    rcases hm_in.2 with h1 | h2
    · exact ⟨G'.v e_in, Or.inr ⟨h1, rfl⟩⟩
    · exact ⟨G'.u e_in, Or.inl ⟨rfl, h2⟩⟩
  have hown_ne_in : D.owner t_in ≠ D.owner h_in := by
    have hne := ((isOuterMacro_iff D cert (outerPrunedOrigEdge D cert e_in)).mp hm_in.1).1
    rcases hst_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hne
    · rw [← h1, ← h2]; exact Ne.symm hne
  have hint_in := D.intercell_bounds hmst (e := outerPrunedOrigEdge D cert e_in) hst_in hown_ne_in
  have hpt_hin_pz : PivotTreeReachable D leW (D.owner h_in) pz :=
    outer_dirWalk_owners_pivotTreeReachable D cert hmst hle0 hdown q_in hqin_le
  have hpt_tin_hin : PivotTreeReachable D leW (D.owner t_in) (D.owner h_in) :=
    (pivotTreeReachable_iff_sigma D hle0 hdown (D.owner_mem_A _) (D.owner_mem_A _)).mpr
      (hdown hint_in.2.2 hwe_in_le)
  have hpt_pz_tin : PivotTreeReachable D leW pz (D.owner t_in) :=
    Relation.ReflTransGen.trans (pivotTreeReachable_symm D hpt_hin_pz)
      (pivotTreeReachable_symm D hpt_tin_hin)
  have h1_piv : OuterDirThresholdReach D cert hmst leW
      (.ord (P.outNativeState pz)) (.ord (P.outNativeState (D.owner t_in))) :=
    (outer_pivotTreeReachable_dirThresholdSCC D cert hmst hle0 hdown hpt_pz_tin).1
  obtain ⟨q_climb, _, hqc_max⟩ := outer_owner_tree_climb D cert hmst t_in
  have h1_climb : OuterDirThresholdReach D cert hmst leW
      (.ord (P.outNativeState (D.owner t_in))) (.ord (P.outNativeState t_in)) :=
    ⟨q_climb, hdown (hqc_max.trans hint_in.1) hwe_in_le⟩
  have h1_mac : OuterDirThresholdReach D cert hmst leW
      (.ord (P.outNativeState t_in)) (.ord (P.inNativeState h_in)) := by
    have harc : AugHasArc D cert hmst (.ord (P.outNativeState t_in)) (.ord (P.inNativeState h_in))
        (.ord (.macroReset e_in)) :=
      ⟨P.outNativeState t_in, P.inNativeState h_in, rfl, rfl, ⟨hm_in.1, hst_in, rfl⟩⟩
    exact ⟨.cons (.ord (.macroReset e_in)) harc (.nil _), by
      simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen]
      rw [max_eq_left (G'.w_nonneg e_in)]; exact hwe_in_le⟩
  have h1_rad : OuterDirThresholdReach D cert hmst leW (.ord (P.inNativeState h_in)) z :=
    ⟨q_in, hqin_le⟩
  have h_pz_to_z : OuterDirThresholdReach D cert hmst leW (.ord (P.outNativeState pz)) z :=
    outerDirThresholdReach_trans D cert hmst h1_piv
      (outerDirThresholdReach_trans D cert hmst h1_climb
        (outerDirThresholdReach_trans D cert hmst h1_mac h1_rad))
  -- 2. Return direction `z → .ord (pz, outNative)`:
  obtain ⟨h_out, hst_out⟩ : ∃ h_out : Fin G.n, G'.toMultigraph.EdgeStep (P.statePhys y_out) h_out e_out := by
    rcases hm_out.2 with h1 | h2
    · exact ⟨G'.v e_out, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨G'.u e_out, Or.inr ⟨rfl, h2⟩⟩
  have hown_ne_out : D.owner (P.statePhys y_out) ≠ D.owner h_out := by
    have hne := ((isOuterMacro_iff D cert (outerPrunedOrigEdge D cert e_out)).mp hm_out.1).1
    rcases hst_out with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hne
    · rw [← h1, ← h2]; exact Ne.symm hne
  have hint_out := D.intercell_bounds hmst (e := outerPrunedOrigEdge D cert e_out) hst_out hown_ne_out
  have hpt_pz_yout : PivotTreeReachable D leW pz (D.owner (P.statePhys y_out)) :=
    outer_dirWalk_owners_pivotTreeReachable D cert hmst hle0 hdown q_out hqout_le
  have hpt_yout_hout : PivotTreeReachable D leW (D.owner (P.statePhys y_out)) (D.owner h_out) :=
    (pivotTreeReachable_iff_sigma D hle0 hdown (D.owner_mem_A _) (D.owner_mem_A _)).mpr
      (hdown hint_out.2.2 hwe_out_le)
  have hpt_hout_pz : PivotTreeReachable D leW (D.owner h_out) pz :=
    pivotTreeReachable_symm D (Relation.ReflTransGen.trans hpt_pz_yout hpt_yout_hout)
  have h2_rad : OuterDirThresholdReach D cert hmst leW z (.ord y_out) := ⟨q_out, hqout_le⟩
  have h2_mac : OuterDirThresholdReach D cert hmst leW (.ord y_out) (.ord (P.inNativeState h_out)) := by
    have harc : AugHasArc D cert hmst (.ord y_out) (.ord (P.inNativeState h_out))
        (.ord (.macroReset e_out)) :=
      ⟨y_out, P.inNativeState h_out, rfl, rfl, ⟨hm_out.1, hst_out, rfl⟩⟩
    exact ⟨.cons (.ord (.macroReset e_out)) harc (.nil _), by
      simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen]
      rw [max_eq_left (G'.w_nonneg e_out)]; exact hwe_out_le⟩
  obtain ⟨q_desc, _, hqd_max⟩ := outer_owner_tree_descend D cert hmst h_out
  have h2_desc : OuterDirThresholdReach D cert hmst leW
      (.ord (P.inNativeState h_out)) (.ord (P.inNativeState (D.owner h_out))) :=
    ⟨q_desc, hdown (hqd_max.trans hint_out.2.1) hwe_out_le⟩
  have h2_sw : OuterDirThresholdReach D cert hmst leW
      (.ord (P.inNativeState (D.owner h_out))) (.ord (P.outNativeState (D.owner h_out))) := by
    have harc : AugHasArc D cert hmst (.ord (P.inNativeState (D.owner h_out)))
        (.ord (P.outNativeState (D.owner h_out))) (.ord .phaseSwitch) :=
      ⟨P.inNativeState (D.owner h_out), P.outNativeState (D.owner h_out), rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
    exact ⟨.cons (.ord .phaseSwitch) harc (.nil _), by
      simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen, max_self]; exact hle0⟩
  have h2_piv : OuterDirThresholdReach D cert hmst leW
      (.ord (P.outNativeState (D.owner h_out))) (.ord (P.outNativeState pz)) :=
    (outer_pivotTreeReachable_dirThresholdSCC D cert hmst hle0 hdown hpt_hout_pz).1
  have h_z_to_pz : OuterDirThresholdReach D cert hmst leW z (.ord (P.outNativeState pz)) :=
    outerDirThresholdReach_trans D cert hmst h2_rad
      (outerDirThresholdReach_trans D cert hmst h2_mac
        (outerDirThresholdReach_trans D cert hmst h2_desc
          (outerDirThresholdReach_trans D cert hmst h2_sw h2_piv)))
  exact ⟨h_z_to_pz, h_pz_to_z⟩

private theorem outer_blockMST_walk_joinConnected {leW : ℝ → Prop}
    (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    {i j : Fin (blockMultigraph (outerRadialParams D cert hmst) B).n}
    (w : (blockMultigraph (outerRadialParams D cert hmst) B).Walk i j)
    (hw : WalkUsesOnly (blockMST (outerRadialParams D cert hmst) B).edges w)
    (hle : leW w.maxEdge) :
    OuterJoinConnected D cert hmst leW
      (.ord (blockStateEquiv (outerRadialParams D cert hmst) B i).1)
      (.ord (blockStateEquiv (outerRadialParams D cert hmst) B j).1) := by
  induction w with
  | nil _ => exact Relation.ReflTransGen.refl
  | cons e hstep rest ih =>
    rename_i i₀ j₀ _
    have hstep_j : OuterJoinEdge D cert hmst leW
        (.inl (.ord (blockStateEquiv (outerRadialParams D cert hmst) B i₀).1))
        (.inl (.ord (blockStateEquiv (outerRadialParams D cert hmst) B j₀).1)) := by
      refine ⟨(blockMultigraph (outerRadialParams D cert hmst) B).w e,
        ⟨B, e, hw.1, rfl, ?_⟩, hdown (le_max_left _ _) hle⟩
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact Relation.ReflTransGen.head hstep_j (ih hw.2 (hdown (le_max_right _ _) hle))

/-- **Lemma 8.3 (`lem:support`, unified for both `≤ W` and `< W`)**:
For any downward-closed threshold predicate `leW : ℝ → Prop` with `leW 0`, two augmented states
`z₁, z₂` lie in the same undirected connected component of the outer threshold join graph
(retaining ordinary block MST edges, state-to-owner-auxiliary joins at `augTheta`, and pivot
corridor edges satisfying `leW`) IF AND ONLY IF they lie in the same strongly connected component
of the directed augmented outer state graph on arcs of length satisfying `leW`! -/
theorem outer_threshold_join_iff_scc {leW : ℝ → Prop}
    (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (z₁ z₂ : AugState D cert hmst) :
    OuterJoinConnected D cert hmst leW z₁ z₂ ↔ OuterDirThresholdSCC D cert hmst leW z₁ z₂ := by
  let G' := outerPrunedGraph D cert hmst
  let P := outerRadialParams D cert hmst
  constructor
  · -- Direction 1: `OuterJoinConnected → OuterDirThresholdSCC`.
    let rep : OuterJoinVertex D cert hmst → AugState D cert hmst
      | .inl z => z
      | .inr p => .ord (P.outNativeState p.1)
    have hstep_scc : ∀ a c : OuterJoinVertex D cert hmst, OuterJoinEdge D cert hmst leW a c →
        OuterDirThresholdSCC D cert hmst leW (rep a) (rep c) := by
      intro a c hac
      cases a with
      | inl x =>
        cases c with
        | inl y =>
          cases x with
          | ord ox =>
            cases y with
            | ord oy =>
              obtain ⟨w, hbm, hlw⟩ := hac
              obtain ⟨e, harc, hwe⟩ := hasArc_of_isBlockMSTEdge P hbm
              have h1 : OuterDirThresholdReach D cert hmst leW (.ord ox) (.ord oy) :=
                ⟨.cons (.ord (.intrastate e)) ⟨ox, oy, rfl, rfl, harc⟩ (.nil _), by
                  simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen]
                  rw [max_eq_left (G'.w_nonneg e), hwe]; exact hlw⟩
              have h2 : OuterDirThresholdReach D cert hmst leW (.ord oy) (.ord ox) :=
                ⟨.cons (.ord (.intrastate e)) ⟨oy, ox, rfl, rfl, P.hasArc_intrastate_symm harc⟩ (.nil _), by
                  simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen]
                  rw [max_eq_left (G'.w_nonneg e), hwe]; exact hlw⟩
              exact ⟨h1, h2⟩
            | treeIn _ => cases hac
            | treeOut _ => cases hac
          | treeIn _ => cases hac
          | treeOut _ => cases hac
        | inr p =>
          simp only [OuterJoinEdge] at hac
          obtain ⟨hown, th, hth, hlw⟩ := hac
          have hs := outer_theta_leW_dirThresholdSCC D cert hmst hle0 hdown hth hlw
          simpa [rep, hown] using hs
      | inr p =>
        cases c with
        | inl z =>
          simp only [OuterJoinEdge] at hac
          obtain ⟨hown, th, hth, hlw⟩ := hac
          have hs := outer_theta_leW_dirThresholdSCC D cert hmst hle0 hdown hth hlw
          exact outerDirThresholdSCC_symm D cert hmst (by simpa [rep, hown] using hs)
        | inr q =>
          exact outer_corridorStep_dirThresholdSCC D cert hmst hle0 hdown hac
    intro hconn
    have hgen : ∀ a c : OuterJoinVertex D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) a c →
        OuterDirThresholdSCC D cert hmst leW (rep a) (rep c) := by
      intro a c h
      induction h with
      | refl => exact outerDirThresholdSCC_refl D cert hmst hle0 _
      | tail _ hstep ih => exact outerDirThresholdSCC_trans D cert hmst ih (hstep_scc _ _ hstep)
    exact hgen (.inl z₁) (.inl z₂) hconn
  · -- Direction 2: `OuterDirThresholdSCC → OuterJoinConnected`.
    rintro ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    let c := p₁.append p₂
    have hc_le : leW c.maxArcLen := by
      rw [AugStateWalk.maxArcLen_append]
      rcases le_total p₁.maxArcLen p₂.maxArcLen with h | h
      · rw [max_eq_right h]; exact hp₂
      · rw [max_eq_left h]; exact hp₁
    by_cases hmf : c.isMacroFree
    · -- Case A: `c` is macro-free, so `augPot z₁ = augPot z₂` and every arc on `p₁` is ordinary intrastate!
      have ⟨hmf₁, hmf₂⟩ := (AugStateWalk.isMacroFree_append p₁ p₂).mp hmf
      have hpot_eq : augPot D cert hmst z₁ = augPot D cert hmst z₂ := by
        rcases augMacroFree_walk_pot_le D cert hmst p₁ hmf₁ with h1 | h1
        · exact h1
        · rcases augMacroFree_walk_pot_le D cert hmst p₂ hmf₂ with h2 | h2
          · exfalso; rw [h2] at h1; exact RadialParams.lexLt_irrefl _ h1
          · exfalso; exact RadialParams.lexLt_irrefl _ (RadialParams.lexLt_trans h1 h2)
      -- Every macro-free walk `w : a → b` with `augPot a = augPot b` either is `.nil` or stays in one ordinary block!
      have hintra_conn : ∀ {a c' : AugState D cert hmst} (w : AugStateWalk D cert hmst a c'),
          w.isMacroFree → augPot D cert hmst a = augPot D cert hmst c' → leW w.maxArcLen →
          OuterJoinConnected D cert hmst leW a c' := by
        -- First show: if `a = .ord ox`, `c' = .ord oy`, `w` macro-free, `augPot a = augPot c'`, then
        -- `ox` and `oy` lie in the same ordinary block `B` and have a `blockMultigraph` walk of maxEdge `≤ w.maxArcLen`!
        have hintra_walk : ∀ {a c' : AugState D cert hmst} (w : AugStateWalk D cert hmst a c'),
            w.isMacroFree → augPot D cert hmst a = augPot D cert hmst c' →
            (a = c') ∨
            (∃ (ox oy : RadialParams.StateVertex P) (B : Fin P.numBlocks)
               (ha : P.blockOf ox = B) (hc' : P.blockOf oy = B),
              a = .ord ox ∧ c' = .ord oy ∧
              ∃ pw : (blockMultigraph P B).Walk
                  ((blockStateEquiv P B).symm ⟨ox, ha⟩)
                  ((blockStateEquiv P B).symm ⟨oy, hc'⟩),
                pw.maxEdge ≤ w.maxArcLen) := by
          intro a c' w
          induction w with
          | nil a => intro _ _; exact Or.inl rfl
          | cons k harc rest ih =>
            intro ⟨hnm, hrmf⟩ hpoteq
            have hk_intra : k.isIntrastate = true := by
              by_contra hni
              have hlt1 := augMacroFree_nonIntrastate_pot_lt D cert hmst harc hnm (Bool.eq_false_iff.mpr hni)
              rcases augMacroFree_walk_pot_le D cert hmst rest hrmf with heq2 | hlt2
              · rw [heq2, ← hpoteq] at hlt1; exact RadialParams.lexLt_irrefl _ hlt1
              · rw [← hpoteq] at hlt2; exact RadialParams.lexLt_irrefl _ (RadialParams.lexLt_trans hlt1 hlt2)
            cases k with
            | ord k' =>
              cases k' with
              | intrastate e =>
                obtain ⟨ox, oy, rfl, rfl, he⟩ := harc
                have hpot_xy := augIntrastate_preserves_pot D cert hmst ⟨ox, oy, rfl, rfl, he⟩
                let B := P.blockOf ox
                have hoy_B : P.blockOf oy = B :=
                  (P.blockOf_eq_iff oy ox).mpr (Relation.ReflTransGen.single ⟨e, P.hasArc_intrastate_symm he⟩)
                let ix := (blockStateEquiv P B).symm ⟨ox, rfl⟩
                let iy := (blockStateEquiv P B).symm ⟨oy, hoy_B⟩
                have hmem : (ix, iy, e) ∈ blockEdgeList P B := by
                  apply (mem_blockEdgeList P B ix iy e).mpr
                  simpa [ix, iy] using he
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
                have hst_b : (blockMultigraph P B).EdgeStep ix iy ⟨idx, hidx⟩ := by
                  left; change (blockEdgeList P B)[idx].1 = ix ∧ (blockEdgeList P B)[idx].2.1 = iy
                  rw [hget]; exact ⟨rfl, rfl⟩
                have hw_idx : (blockMultigraph P B).w ⟨idx, hidx⟩ = G'.w e := by
                  change G'.w (blockEdgeList P B)[idx].2.2 = G'.w e; rw [hget]
                rcases ih hrmf (hpot_xy.symm.trans hpoteq) with rfl | ⟨oy', oz, B', hyB', hzB', hEq, rfl, pw_rest, hpw_max⟩
                · right
                  refine ⟨ox, oy, B, rfl, hoy_B, rfl, rfl,
                    @Multigraph.Walk.cons (blockMultigraph P B) ix iy iy ⟨idx, hidx⟩ hst_b
                      (@Multigraph.Walk.nil (blockMultigraph P B) iy), ?_⟩
                  simp only [Multigraph.Walk.maxEdge, AugStateWalk.maxArcLen, augArcLen,
                    RadialParams.arcLen, hw_idx]
                  exact max_le_max_left _ rest.maxArcLen_nonneg
                · have hoy_eq : oy = oy' := AugState.ord.inj hEq
                  subst hoy_eq
                  have hB_eq : B' = B := hyB'.symm.trans hoy_B
                  subst hB_eq
                  right
                  refine ⟨ox, oz, B, rfl, hzB', rfl, rfl,
                    @Multigraph.Walk.cons (blockMultigraph P B) ix iy _ ⟨idx, hidx⟩ hst_b pw_rest, ?_⟩
                  simp only [Multigraph.Walk.maxEdge, AugStateWalk.maxArcLen, augArcLen,
                    RadialParams.arcLen, hw_idx]
                  exact max_le_max_left _ hpw_max
              | _ => simp [AugArcKind.isIntrastate, ArcKind.isIntrastate] at hk_intra
            | _ => simp [AugArcKind.isIntrastate] at hk_intra
        intro a c' w hwm hpeq hle_w
        rcases hintra_walk w hwm hpeq with rfl | ⟨ox, oy, B, ha, hc', rfl, rfl, pw, hpw_max⟩
        · exact Relation.ReflTransGen.refl
        · let S := blockMST P B
          have hbt_le : b_T S ((blockStateEquiv P B).symm ⟨ox, ha⟩)
              ((blockStateEquiv P B).symm ⟨oy, hc'⟩) ≤ pw.maxEdge :=
            mst_bottleneck_le (blockMST_isMST P B) pw
          have htp_leW : leW (treePath S ((blockStateEquiv P B).symm ⟨ox, ha⟩)
              ((blockStateEquiv P B).symm ⟨oy, hc'⟩)).maxEdge :=
            hdown (hbt_le.trans hpw_max) hle_w
          have hres := outer_blockMST_walk_joinConnected D cert hmst hdown B
            (treePath S ((blockStateEquiv P B).symm ⟨ox, ha⟩)
              ((blockStateEquiv P B).symm ⟨oy, hc'⟩))
            (treePath_usesOnly S _ _) htp_leW
          have hox_eq : (blockStateEquiv P B ((blockStateEquiv P B).symm ⟨ox, ha⟩)).1 = ox := by
            rw [Equiv.apply_symm_apply]
          have hoy_eq : (blockStateEquiv P B ((blockStateEquiv P B).symm ⟨oy, hc'⟩)).1 = oy := by
            rw [Equiv.apply_symm_apply]
          rw [hox_eq, hoy_eq] at hres
          exact hres
      exact hintra_conn p₁ hmf₁ hpot_eq hp₁
    · -- Case B: `c` uses at least one macro arc!
      have htheta_of_closed : ∀ (z : AugState D cert hmst) (w : AugStateWalk D cert hmst z z),
          ¬ w.isMacroFree → leW w.maxArcLen →
          ∃ th : ℝ, augTheta D cert hmst z = (th : WithTop ℝ) ∧ leW th := by
        intro z w hnotmf hle_w
        have hfirst_mac : ∀ {a c' : AugState D cert hmst} (q : AugStateWalk D cert hmst a c'),
            ¬ q.isMacroFree →
            ∃ (y : RadialParams.StateVertex P) (e : Fin G'.m)
              (pre : AugStateWalk D cert hmst a (.ord y)),
              pre.isMacroFree ∧ IsMacroEndpoint P e (P.statePhys y) ∧
              max (G'.w e) pre.maxArcLen ≤ q.maxArcLen := by
          intro a c' q
          induction q with
          | nil _ => intro h; exact absurd trivial h
          | cons k harc rest ih =>
            intro hnm
            cases k with
            | ord k' =>
              cases k' with
              | macroReset e =>
                obtain ⟨ox, oy, rfl, rfl, hme_arc⟩ := harc
                have hme : IsMacroEndpoint P e (P.statePhys ox) := by
                  refine ⟨hme_arc.1, ?_⟩
                  rcases hme_arc.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
                refine ⟨ox, e, .nil (.ord ox), trivial, hme, ?_⟩
                simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen,
                  max_eq_left (G'.w_nonneg e)]
                exact le_max_left _ _
              | intrastate _ | nearTransfer _ | farTransfer _ | pivotRadial _ | phaseSwitch =>
                have hnot_rest : ¬ rest.isMacroFree := fun hr => hnm ⟨rfl, hr⟩
                obtain ⟨y, e, pre, hpre_mf, hme, hmax_le⟩ := ih hnot_rest
                refine ⟨y, e, .cons _ harc pre, ⟨rfl, hpre_mf⟩, hme, ?_⟩
                simp only [AugStateWalk.maxArcLen]
                have h1 : G'.w e ≤ rest.maxArcLen := le_trans (le_max_left _ _) hmax_le
                have h2 : pre.maxArcLen ≤ rest.maxArcLen := le_trans (le_max_right _ _) hmax_le
                exact max_le (le_trans h1 (le_max_right _ _)) (max_le_max_left _ h2)
            | enterTreeIn | treeInStep _ | treeOutStep _ | exitTreeOut =>
              have hnot_rest : ¬ rest.isMacroFree := fun hr => hnm ⟨rfl, hr⟩
              obtain ⟨y, e, pre, hpre_mf, hme, hmax_le⟩ := ih hnot_rest
              refine ⟨y, e, .cons _ harc pre, ⟨rfl, hpre_mf⟩, hme, ?_⟩
              simp only [AugStateWalk.maxArcLen]
              have h1 : G'.w e ≤ rest.maxArcLen := le_trans (le_max_left _ _) hmax_le
              have h2 : pre.maxArcLen ≤ rest.maxArcLen := le_trans (le_max_right _ _) hmax_le
              exact max_le (le_trans h1 (le_max_right _ _)) (max_le_max_left _ h2)
        have hlast_mac : ∀ {a c' : AugState D cert hmst} (q : AugStateWalk D cert hmst a c'),
            ¬ q.isMacroFree →
            ∃ (h : Fin G.n) (e : Fin G'.m)
              (suf : AugStateWalk D cert hmst (.ord (P.inNativeState h)) c'),
              suf.isMacroFree ∧ IsMacroEndpoint P e h ∧
              max (G'.w e) suf.maxArcLen ≤ q.maxArcLen := by
          have hrec_mf : ∀ {u v w₀ : AugState D cert hmst} (heq : u = v)
              (q : AugStateWalk D cert hmst u w₀),
              q.isMacroFree → (heq ▸ q : AugStateWalk D cert hmst v w₀).isMacroFree := by
            rintro u _ w₀ rfl q h; exact h
          have hrec_max : ∀ {u v w₀ : AugState D cert hmst} (heq : u = v)
              (q : AugStateWalk D cert hmst u w₀),
              (heq ▸ q : AugStateWalk D cert hmst v w₀).maxArcLen = q.maxArcLen := by
            rintro u _ w₀ rfl q; rfl
          intro a c' q
          induction q with
          | nil _ => intro h; exact absurd trivial h
          | cons k harc rest ih =>
            intro hnm
            by_cases hrmf : rest.isMacroFree
            · cases k with
              | ord k' =>
                cases k' with
                | macroReset e =>
                  obtain ⟨ox, oy, rfl, rfl, hme_arc⟩ := harc
                  have hoy_eq : (AugState.ord oy : AugState D cert hmst) =
                      .ord (P.inNativeState (P.statePhys oy)) :=
                    congrArg AugState.ord (Subtype.ext (Prod.ext rfl hme_arc.2.2))
                  have hme : IsMacroEndpoint P e (P.statePhys oy) := by
                    refine ⟨hme_arc.1, ?_⟩
                    rcases hme_arc.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
                  refine ⟨P.statePhys oy, e, hoy_eq ▸ rest, hrec_mf hoy_eq rest hrmf, hme, ?_⟩
                  simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen,
                    hrec_max hoy_eq rest]
                  exact le_refl _
                | intrastate _ | nearTransfer _ | farTransfer _ | pivotRadial _ | phaseSwitch =>
                  exact absurd ⟨rfl, hrmf⟩ hnm
              | enterTreeIn | treeInStep _ | treeOutStep _ | exitTreeOut =>
                exact absurd ⟨rfl, hrmf⟩ hnm
            · obtain ⟨h, e, suf, hsuf_mf, hme, hmax_le⟩ := ih hrmf
              exact ⟨h, e, suf, hsuf_mf, hme, hmax_le.trans (le_max_right _ _)⟩
        obtain ⟨y, e_out, pre, hpre_mf, hm_out, hmax_out⟩ := hfirst_mac w hnotmf
        obtain ⟨h, e_in, suf, hsuf_mf, hm_in, hmax_in⟩ := hlast_mac w hnotmf
        have hI_le : augI_star D cert hmst z ≤ (w.maxArcLen : WithTop ℝ) :=
          (augI_star_le_of_walk D cert hmst hm_in suf hsuf_mf).trans (WithTop.coe_le_coe.mpr hmax_in)
        have hO_le : augO_star D cert hmst z ≤ (w.maxArcLen : WithTop ℝ) :=
          (augO_star_le_of_walk D cert hmst hm_out pre hpre_mf).trans (WithTop.coe_le_coe.mpr hmax_out)
        have hth_le : augTheta D cert hmst z ≤ (w.maxArcLen : WithTop ℝ) := max_le hI_le hO_le
        obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp
          (ne_of_lt (lt_of_le_of_lt hth_le (WithTop.coe_lt_top _)))
        exact ⟨th, hth.symm, hdown (WithTop.coe_le_coe.mp (hth ▸ hth_le)) hle_w⟩
      have hc'_nmf : ¬ (p₂.append p₁).isMacroFree := fun h => by
        rw [AugStateWalk.isMacroFree_append] at h
        exact hmf ((AugStateWalk.isMacroFree_append p₁ p₂).mpr ⟨h.2, h.1⟩)
      have hc'_le : leW (p₂.append p₁).maxArcLen := by
        rw [AugStateWalk.maxArcLen_append]
        rcases le_total p₂.maxArcLen p₁.maxArcLen with h | h
        · rw [max_eq_right h]; exact hp₁
        · rw [max_eq_left h]; exact hp₂
      obtain ⟨th₁, hth₁, hle₁⟩ := htheta_of_closed z₁ c hmf hc_le
      obtain ⟨th₂, hth₂, hle₂⟩ := htheta_of_closed z₂ (p₂.append p₁) hc'_nmf hc'_le
      let p₁_own : { p : Fin G.n // p ∈ D.A } := ⟨D.owner (augPhys D cert hmst z₁), D.owner_mem_A _⟩
      let p₂_own : { p : Fin G.n // p ∈ D.A } := ⟨D.owner (augPhys D cert hmst z₂), D.owner_mem_A _⟩
      have hjoin₁ : OuterJoinEdge D cert hmst leW (.inl z₁) (.inr p₁_own) := by
        simp only [OuterJoinEdge]; exact ⟨rfl, th₁, hth₁, hle₁⟩
      have hjoin₂ : OuterJoinEdge D cert hmst leW (.inr p₂_own) (.inl z₂) := by
        simp only [OuterJoinEdge]; exact ⟨rfl, th₂, hth₂, hle₂⟩
      have hpiv_r : PivotTreeReachable D leW p₁_own.1 p₂_own.1 :=
        outer_dirWalk_owners_pivotTreeReachable D cert hmst hle0 hdown p₁ hp₁
      have hlift_piv : ∀ (a c' : Fin G.n), PivotTreeReachable D leW a c' →
          ∀ (ha : a ∈ D.A) (hc' : c' ∈ D.A),
            Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) (.inr ⟨a, ha⟩) (.inr ⟨c', hc'⟩) := by
        intro a c' hab
        induction hab with
        | refl => intro _ _; exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rename_i r s _
          intro ha hs
          have hr : r ∈ D.A := by
            obtain ⟨e, _, _, hor⟩ := hstep
            rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> exact D.owner_mem_A _
          exact Relation.ReflTransGen.tail (ih ha hr) hstep
      exact Relation.ReflTransGen.head hjoin₁
        (Relation.ReflTransGen.tail (hlift_piv _ _ hpiv_r p₁_own.2 p₂_own.2) hjoin₂)

/-- **Lemma 8.3 (`lem:support`, non-strict threshold `≤ W`)**. -/
theorem outer_threshold_join_le_iff_scc {W : ℝ} (hW : 0 < W) (z₁ z₂ : AugState D cert hmst) :
    OuterJoinConnected D cert hmst (· ≤ W) z₁ z₂ ↔
      OuterDirThresholdSCC D cert hmst (· ≤ W) z₁ z₂ :=
  outer_threshold_join_iff_scc D cert hmst (leW := (· ≤ W)) (le_of_lt hW)
    (fun hac hc => hac.trans hc) z₁ z₂

/-- **Lemma 8.3 (`lem:support`, strict threshold `< W`)**. -/
theorem outer_threshold_join_lt_iff_scc {W : ℝ} (hW : 0 < W) (z₁ z₂ : AugState D cert hmst) :
    OuterJoinConnected D cert hmst (· < W) z₁ z₂ ↔
      OuterDirThresholdSCC D cert hmst (· < W) z₁ z₂ :=
  outer_threshold_join_iff_scc D cert hmst (leW := (· < W)) hW
    (fun hac hc => lt_of_le_of_lt hac hc) z₁ z₂


/-- Exact equivalence between `StateDirSCC` on `outerStateGraph`, `OuterDirThresholdSCC`, and
`OuterJoinConnected` (Lemma 8.3 transferred to `outerStateGraph`). -/
theorem outerStateGraph_scc_iff_join {leW : ℝ → Prop}
    (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (u v : Fin (outerStateGraph D cert hmst).N) :
    StateDirSCC (outerStateGraph D cert hmst)
      (fun i => leW ((outerStateGraph D cert hmst).len i)) u v ↔
    OuterJoinConnected D cert hmst leW
      ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  rw [outer_threshold_join_iff_scc D cert hmst hle0 hdown]
  constructor
  · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    obtain ⟨w1, _, hw1⟩ := stateGraphWalkToAug D cert hmst q1
    obtain ⟨w2, _, hw2⟩ := stateGraphWalkToAug D cert hmst q2
    exact ⟨⟨w1, hw1 leW hle0 hq1⟩, ⟨w2, hw2 leW hle0 hq2⟩⟩
  · rintro ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    obtain ⟨q1, _, hq1⟩ := augWalkToStateGraph D cert hmst w1
    obtain ⟨q2, _, hq2⟩ := augWalkToStateGraph D cert hmst w2
    have hcast : ∀ {a₁ b₁ a₂ b₂ : Fin (outerStateGraph D cert hmst).N}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (q : (outerStateGraph D cert hmst).Walk a₁ b₁)
        {Q : Fin (outerStateGraph D cert hmst).M → Prop},
        StateWalkAllArcs Q q → StateWalkAllArcs Q (ha ▸ hb ▸ q) := by
      rintro _ _ _ _ rfl rfl _ _ h; exact h
    have h1 := Equiv.apply_symm_apply (outerStateEquiv D cert hmst) u
    have h2 := Equiv.apply_symm_apply (outerStateEquiv D cert hmst) v
    exact ⟨⟨h1 ▸ h2 ▸ q1, hcast h1 h2 q1 (hq1 leW (fun a ha => hdown ha hw1))⟩,
           ⟨h2 ▸ h1 ▸ q2, hcast h2 h1 q2 (hq2 leW (fun a ha => hdown ha hw2))⟩⟩


/-! ### Constructive `buildOuterStateGraphAndThreshold` in `Comp` (`O(m + N * tau N)`) -/

/-- Bundled outer state graph and threshold-component data (Section 8.1):
the pruned graph, outer radial parameters (`K = 16`), exact propagation values
`I_0, O_0, B_0, I_*, O_*, theta`, and ordinary block MSTs. -/
structure OuterStateData {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) where
  prunedGraph : PosGraph
  prunedGraph_eq : prunedGraph = outerPrunedGraph D cert hmst
  radialParams : RadialParams (outerPrunedGraph D cert hmst)
  radialParams_eq : radialParams = outerRadialParams D cert hmst
  I0 : AugState D cert hmst → WithTop ℝ
  O0 : AugState D cert hmst → WithTop ℝ
  B0 : AugState D cert hmst → WithTop ℝ
  Istar : AugState D cert hmst → WithTop ℝ
  Ostar : AugState D cert hmst → WithTop ℝ
  th : AugState D cert hmst → WithTop ℝ
  blockEdgeBuckets : Fin (outerRadialParams D cert hmst).numBlocks →
    List (RadialParams.StateVertex (outerRadialParams D cert hmst) ×
      RadialParams.StateVertex (outerRadialParams D cert hmst) ×
      Fin (outerPrunedGraph D cert hmst).m)
  blockEdgeBuckets_eq : blockEdgeBuckets =
    bucketIntrastateEdges (outerRadialParams D cert hmst)
      (scanIntrastateEdges (outerRadialParams D cert hmst))
  blkMST : ∀ B : Fin (outerRadialParams D cert hmst).numBlocks,
    SpanningTree (blockMultigraph (outerRadialParams D cert hmst) B)
  I0_eq : I0 = augI_0 D cert hmst
  O0_eq : O0 = augO_0 D cert hmst
  B0_eq : B0 = augB_0 D cert hmst
  Istar_eq : Istar = augI_star D cert hmst
  Ostar_eq : Ostar = augO_star D cert hmst
  th_eq : th = augTheta D cert hmst
  blkMST_isMST : ∀ B, (blkMST B).IsMST

/-- Constructive build of the augmented outer state graph and threshold data in `Comp`
running in deterministic `O(m + N * tau N)` operations:
1. Radial edge deletion scan `w > J_x + J_y + d_e` (`O(m)` ops).
2. Base-`16` near-component grid construction, ordinary radial copying (`logK = 4`, constant),
   and special owner-tree states/arcs (`O(m + N)` ops).
3. Block discovery, macro-free block DAG topological order (`O(m + N)` ops), and block MSTs
   via `buildMST` (`O(m + N * tau N)` ops).
4. Forward and reverse DAG/tree bottleneck sweeps for `I_0, O_0, B_0, I_*, O_*, theta`
   (`O(m + N)` ops). -/
noncomputable def buildOuterStateGraphAndThreshold :
    Comp (OuterStateData D cert hmst) :=
  let P := outerRadialParams D cert hmst
  let base := buildOuterBaseValues D cert hmst
  -- 1. Radial deletion test (`2` additions + `1` comparison per edge) and `K = 16` grid/copying (`O(m + N)`).
  Comp.bind (buildOuterPrunedEdges D cert) fun edges =>
    Comp.bind (Comp.emitN .realCompare (5 * G.m + 8 * G.n) ()) fun _ =>
      -- 2. Emit `≤ 6N` states, `≤ 8m + 12N` arcs, and compute macro-free block DAG topo order (`O(m + N)`).
      Comp.bind (buildCertifiedBlockBuckets P) fun buckets =>
        -- 3. Compute ordinary block MSTs via `buildMST` (`O(m + N * tau N)`).
        Comp.bind (buildCertifiedBlockMSTs P) fun trees =>
          -- 4. Consume the computed forward/reverse DAG labels and pointwise maxima.
          Comp.bind base fun baseValues =>
          Comp.bind (buildOuterStarValues D cert hmst trees.val trees.property) fun starValues =>
          Comp.bind (Comp.emitN .realCompare (32 * G.m + 64 * G.n) ()) fun _ =>
            Comp.pure
              { prunedGraph := outerGraphFromEdges D cert edges.val edges.property hmst
                prunedGraph_eq := outerGraphFromEdges_eq D cert edges.val edges.property hmst
                radialParams := P
                radialParams_eq := rfl
                I0 := baseValues.incoming
                O0 := baseValues.outgoing
                B0 := baseValues.base
                Istar := starValues.incoming
                Ostar := starValues.outgoing
                th := starValues.threshold
                blockEdgeBuckets := buckets.val
                blockEdgeBuckets_eq := buckets.property
                blkMST := trees.val
                I0_eq := baseValues.incoming_eq
                O0_eq := baseValues.outgoing_eq
                B0_eq := baseValues.base_eq
                Istar_eq := starValues.incoming_eq
                Ostar_eq := starValues.outgoing_eq
                th_eq := starValues.threshold_eq
                blkMST_isMST := trees.property }

/-- **Running Time of `buildOuterStateGraphAndThreshold`**: `O(m + N * tau N)` deterministic ops! -/
theorem buildOuterStateGraphAndThreshold_cost_le :
    ((buildOuterStateGraphAndThreshold D cert hmst).cost : ℝ) ≤
      250000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  let P := outerRadialParams D cert hmst
  have hpr := buildOuterPrunedEdges_cost D cert
  have hprR : ((buildOuterPrunedEdges D cert).cost : ℝ) ≤ 7 * (G.m : ℝ) := by exact_mod_cast hpr
  have hb := buildIntrastateBuckets_scan_cost_le P
  have hm := buildAllBlockMSTs_cost_le P
  have hpm := outerPrunedGraph_m_le D cert hmst
  have hbR : ((buildCertifiedBlockBuckets P).cost : ℝ) ≤ 192 * (G.m : ℝ) := by
    simp only [buildCertifiedBlockBuckets_cost]
    exact_mod_cast hb.trans (Nat.mul_le_mul_left 192 hpm)
  have hmR : ((buildCertifiedBlockMSTs P).cost : ℝ) ≤
      200000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
    simp only [buildCertifiedBlockMSTs_cost]
    have hpmR : ((outerPrunedGraph D cert hmst).m : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast hpm
    have hpn : (outerPrunedGraph D cert hmst).n = G.n := rfl
    rw [hpn] at hm
    nlinarith
  have hbase : ((buildOuterBaseValues D cert hmst).cost : ℝ) ≤
      842 * ((G.m : ℝ) + (G.n : ℝ)) := by
    exact_mod_cast buildOuterBaseValues_cost D cert hmst
  have hstars : ∀ (trees : ∀ C, SpanningTree (blockMultigraph P C))
      (htrees : ∀ C, (trees C).IsMST),
      ((buildOuterStarValues D cert hmst trees htrees).cost : ℝ) ≤
        4100 * ((G.m : ℝ) + (G.n : ℝ)) := by
    intro trees htrees
    exact_mod_cast buildOuterStarValues_cost D cert hmst trees htrees
  unfold buildOuterStateGraphAndThreshold
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  change ((buildOuterPrunedEdges D cert).cost : ℝ) + (_ + (((buildCertifiedBlockBuckets P).cost : ℝ) +
    (((buildCertifiedBlockMSTs P).cost : ℝ) + _))) ≤ _
  have hstar := hstars (buildCertifiedBlockMSTs P).val.val (buildCertifiedBlockMSTs P).val.property
  have ht := tau_ge_two G.n
  have hn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hmg : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  nlinarith

end OuterSupport

end SSSP.Outer
