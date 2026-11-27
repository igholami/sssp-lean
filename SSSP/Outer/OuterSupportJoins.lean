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

theorem outer_blockMST_walk_joinConnected {leW : ℝ → Prop}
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

end OuterSupport

end SSSP.Outer
