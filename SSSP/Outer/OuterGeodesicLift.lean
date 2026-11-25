import SSSP.Outer.OuterPrunedGraph
import SSSP.Local.LocalHierarchy

/-!
# Augmented Outer State Graph, Geodesic Lift, and Block Quotient DAG (Section 8.1: Lemmas 8.1–8.2)

Formalizes:
1. **Augmented outer state graph (`AugState`, `AugHasArc`, `AugStateWalk`)**: adds singleton-block
   special owner-tree states `treeIn v`, `treeOut v` for every non-pivot `v ∉ D.A` with zero-cost
   entry/exit and physical owner-tree edges, proving `≤ 6 * N` states, `≤ 8 * m + 12 * N` arcs,
   exact physical walk projection (no underestimates), geodesic realization
   (`outer_augmented_geodesic_lift`), and acyclicity of the augmented macro-free block quotient
   (`augmentedBlockQuotient_isDAG`).
2. **Outer `StateGraph` packaging (`outerStateGraph`)**: packages `AugState` and `AugHasArc` as a
   `StateGraph G.toMultigraph` with `N ≤ 6 * G.n`, `M ≤ 8 * G.m + 12 * G.n`, and exact geodesic
   realization from `outerNativeIn s` (`outerStateGraph_geodesic_lift`).
-/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 3: Augmented Outer State Graph with Special Owner-Tree States (`v_in`, `v_out`) -/

section AugmentedOuterStateGraph

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

/-! ### Owner-Tree Parent Pointers and Depth -/

/-- Hop depth of vertex `v` in its owner tree (distance in edges from `v` to `D.owner v`). -/
noncomputable def ownerDepth (v : Fin G.n) : ℕ :=
  (treePath T v (D.owner v)).edges

theorem ownerDepth_eq_zero_iff (v : Fin G.n) : ownerDepth D v = 0 ↔ v ∈ D.A := by
  unfold ownerDepth
  constructor
  · intro h0
    have haux : ∀ {a c : Fin G.n} (w : G.toMultigraph.Walk a c), w.edges = 0 → a = c := by
      intro a c w hw
      cases w with
      | nil _ => rfl
      | cons _ _ _ => simp [Multigraph.Walk.edges] at hw
    have heq : v = D.owner v := haux (treePath T v (D.owner v)) h0
    rw [heq]; exact D.owner_mem_A v
  · intro hvA
    rw [D.owner_self_of_mem_A v hvA, treePath_self]; rfl

theorem ownerDepth_pos_of_notMem_A {v : Fin G.n} (hv : v ∉ D.A) : 0 < ownerDepth D v := by
  by_contra h0
  have hzero : ownerDepth D v = 0 := by omega
  exact hv ((ownerDepth_eq_zero_iff D v).mp hzero)

theorem exists_treeParent_owner {v : Fin G.n} (hv : v ∉ D.A) :
    ∃ u : Fin G.n, treeParent T (D.owner v) v = some u := by
  cases h : treeParent T (D.owner v) v with
  | some u => exact ⟨u, rfl⟩
  | none =>
    exfalso
    have hveq := (treeParent_eq_none_iff T (D.owner v) v).mp h
    exact hv (hveq ▸ D.owner_mem_A v)

/-- Unique parent of a non-pivot vertex `v ∉ D.A` in its owner tree (the first step along
`treePath T v (D.owner v)`). -/
noncomputable def ownerParent (v : Fin G.n) (hv : v ∉ D.A) : Fin G.n :=
  (exists_treeParent_owner D hv).choose

theorem treeParent_owner_eq_some {v : Fin G.n} (hv : v ∉ D.A) :
    treeParent T (D.owner v) v = some (ownerParent D v hv) :=
  (exists_treeParent_owner D hv).choose_spec

/-- Unique parent edge in `T.edges \ D.cutEdges` of a non-pivot vertex `v ∉ D.A`. -/
noncomputable def ownerParentEdge (v : Fin G.n) (hv : v ∉ D.A) : Fin G.m :=
  (treeParent_some_spec T (D.owner v) v (ownerParent D v hv) (treeParent_owner_eq_some D hv)).choose

theorem ownerParentEdge_spec {v : Fin G.n} (hv : v ∉ D.A) :
    ownerParentEdge D v hv ∈ T.edges \ D.cutEdges ∧
    G.toMultigraph.EdgeStep v (ownerParent D v hv) (ownerParentEdge D v hv) ∧
    D.owner (ownerParent D v hv) = D.owner v ∧
    ownerDepth D v = ownerDepth D (ownerParent D v hv) + 1 ∧
    G.w (ownerParentEdge D v hv) ≤ D.r v ∧
    D.r (ownerParent D v hv) ≤ D.r v := by
  have hspec :=
    (treeParent_some_spec T (D.owner v) v (ownerParent D v hv) (treeParent_owner_eq_some D hv)).choose_spec
  obtain ⟨heT, hstep, _, hdep, htp⟩ := hspec
  have hown_tp := owner_treePath_usesOnly D v
  rw [htp] at hown_tp
  have he_forest : ownerParentEdge D v hv ∈ T.edges \ D.cutEdges := hown_tp.1
  have hown_eq : D.owner (ownerParent D v hv) = D.owner v :=
    ((D.owner_eq_iff (ownerParent D v hv) v).mpr
      (reachableIn_symm (reachableIn_of_edge he_forest hstep)))
  have hdep' : ownerDepth D v = ownerDepth D (ownerParent D v hv) + 1 := by
    unfold ownerDepth; rw [hown_eq]; exact hdep
  have hw_le : G.w (ownerParentEdge D v hv) ≤ D.r v := by
    simp only [OwnerDecomp.r_eq]; unfold b_T; rw [htp]; exact le_max_left _ _
  have hr_le : D.r (ownerParent D v hv) ≤ D.r v := by
    simp only [OwnerDecomp.r_eq]; unfold b_T; rw [hown_eq, htp]; exact le_max_right _ _
  exact ⟨he_forest, hstep, hown_eq, hdep', hw_le, hr_le⟩

/-- Surviving edge index in `outerPrunedGraph` for the owner-tree parent edge of `v ∉ D.A`. -/
noncomputable def ownerParentPrunedEdge (v : Fin G.n) (hv : v ∉ D.A) :
    Fin (outerPrunedGraph D cert hmst).m :=
  outerPrunedEdgeIdx D cert (ownerParentEdge D v hv)
    (ownerForest_edge_mem_outerPrunedEdgeList D cert hmst (ownerParentEdge_spec D hv).1)

@[simp] theorem outerPrunedOrigEdge_ownerParent (v : Fin G.n) (hv : v ∉ D.A) :
    outerPrunedOrigEdge D cert (ownerParentPrunedEdge D cert hmst v hv) = ownerParentEdge D v hv :=
  outerPrunedOrigEdge_idx D cert _ _

theorem ownerParentPrunedEdge_step {v : Fin G.n} (hv : v ∉ D.A) :
    let u : Fin G.n := ownerParent D v hv
    (outerPrunedGraph D cert hmst).toMultigraph.EdgeStep v u
      (ownerParentPrunedEdge D cert hmst v hv) := by
  change (G.u (outerPrunedOrigEdge D cert _) = v ∧ G.v (outerPrunedOrigEdge D cert _) = ownerParent D v hv) ∨
    (G.u (outerPrunedOrigEdge D cert _) = ownerParent D v hv ∧ G.v (outerPrunedOrigEdge D cert _) = v)
  rw [outerPrunedOrigEdge_ownerParent]
  exact (ownerParentEdge_spec D hv).2.1

theorem ownerParentPrunedEdge_w {v : Fin G.n} (hv : v ∉ D.A) :
    (outerPrunedGraph D cert hmst).w (ownerParentPrunedEdge D cert hmst v hv) =
      G.w (ownerParentEdge D v hv) := by
  change G.w (outerPrunedOrigEdge D cert _) = _
  rw [outerPrunedOrigEdge_ownerParent]

/-! ### Augmented States, Arcs, and Walks -/

/-- States of the augmented outer state graph (Section 8.1):
ordinary radial states plus two singleton-block special owner-tree states `treeIn v`, `treeOut v`
for each non-pivot vertex `v ∉ D.A`. -/
inductive AugState (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) where
  | ord (z : RadialParams.StateVertex (outerRadialParams D cert hmst))
  | treeIn (v : { v : Fin G.n // v ∉ D.A })
  | treeOut (v : { v : Fin G.n // v ∉ D.A })

/-- Equivalence between `AugState` and the explicit finite sum of ordinary and special states. -/
noncomputable def augStateEquiv :
    AugState D cert hmst ≃
      RadialParams.StateVertex (outerRadialParams D cert hmst) ⊕
        { v : Fin G.n // v ∉ D.A } ⊕ { v : Fin G.n // v ∉ D.A } where
  toFun
    | .ord z => .inl z
    | .treeIn v => .inr (.inl v)
    | .treeOut v => .inr (.inr v)
  invFun
    | .inl z => .ord z
    | .inr (.inl v) => .treeIn v
    | .inr (.inr v) => .treeOut v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with z | v | v <;> rfl

noncomputable instance : Fintype (AugState D cert hmst) :=
  Fintype.ofEquiv _ (augStateEquiv D cert hmst).symm

/-- Total number of augmented outer states is `O(N)` (`≤ 6 * N`). -/
theorem card_augState_le : Fintype.card (AugState D cert hmst) ≤ 6 * G.n := by
  rw [Fintype.card_congr (augStateEquiv D cert hmst), Fintype.card_sum, Fintype.card_sum]
  have h1 : Fintype.card (RadialParams.StateVertex (outerRadialParams D cert hmst)) ≤ 4 * G.n :=
    (outerRadialParams D cert hmst).card_stateVertex_le
  have h2 : Fintype.card { v : Fin G.n // v ∉ D.A } ≤ G.n :=
    (Fintype.card_subtype_le _).trans (by simp)
  omega

/-- Physical vertex projected from an augmented state. -/
noncomputable def augPhys : AugState D cert hmst → Fin G.n
  | .ord z => (outerRadialParams D cert hmst).statePhys z
  | .treeIn v => v.1
  | .treeOut v => v.1

/-- Arc kinds in the augmented outer state graph. -/
inductive AugArcKind (m : ℕ) where
  | ord (k : RadialParams.ArcKind m)
  | enterTreeIn
  | treeInStep (i : Fin m)
  | treeOutStep (i : Fin m)
  | exitTreeOut

/-- Length of an augmented arc (`0` for `enterTreeIn`/`exitTreeOut`/`phaseSwitch`,
physical edge weight otherwise). -/
noncomputable def augArcLen (k : AugArcKind (outerPrunedGraph D cert hmst).m) : ℝ :=
  match k with
  | .ord k' => (outerRadialParams D cert hmst).arcLen k'
  | .enterTreeIn => 0
  | .treeInStep i => (outerPrunedGraph D cert hmst).w i
  | .treeOutStep i => (outerPrunedGraph D cert hmst).w i
  | .exitTreeOut => 0

theorem augArcLen_nonneg (k : AugArcKind (outerPrunedGraph D cert hmst).m) :
    0 ≤ augArcLen D cert hmst k := by
  cases k with
  | ord k' => exact (outerRadialParams D cert hmst).arcLen_nonneg k'
  | enterTreeIn => exact le_refl 0
  | treeInStep i => exact (outerPrunedGraph D cert hmst).w_nonneg i
  | treeOutStep i => exact (outerPrunedGraph D cert hmst).w_nonneg i
  | exitTreeOut => exact le_refl 0

def AugArcKind.isMacro {m : ℕ} : AugArcKind m → Bool
  | .ord k => k.isMacro
  | _ => false

def AugArcKind.isIntrastate {m : ℕ} : AugArcKind m → Bool
  | .ord k => k.isIntrastate
  | _ => false

/-- Directed arc relation of the augmented outer state graph (Section 8.1):
- Ordinary arcs between ordinary states (including macro arcs, which only have ordinary
  tail and head copies).
- Zero-cost `enterTreeIn` from any ordinary inward copy of non-pivot `v` to `treeIn v`.
- Physical owner-tree edge `treeInStep` from `treeIn v` to its parent `treeIn u` (or to the
  ordinary inward pivot copy `ord (inNativeState u)` when `u ∈ D.A`).
- Physical owner-tree edge `treeOutStep` from `ord (outNativeState u)` (when `u ∈ D.A`) or
  `treeOut u` (when `u ∉ D.A`) down to child `treeOut v`.
- Zero-cost `exitTreeOut` from `treeOut v` to `ord (outNativeState v)`. -/
def AugHasArc (x y : AugState D cert hmst) :
    AugArcKind (outerPrunedGraph D cert hmst).m → Prop
  | .ord k =>
      ∃ (ox oy : RadialParams.StateVertex (outerRadialParams D cert hmst)),
        x = .ord ox ∧ y = .ord oy ∧ (outerRadialParams D cert hmst).HasArc ox oy k
  | .enterTreeIn =>
      ∃ (ox : RadialParams.StateVertex (outerRadialParams D cert hmst))
        (v : { v : Fin G.n // v ∉ D.A }),
        x = .ord ox ∧ y = .treeIn v ∧
        (outerRadialParams D cert hmst).statePhys ox = v.1 ∧
        (outerRadialParams D cert hmst).stateIsInward ox = true
  | .treeInStep i =>
      ∃ (v : { v : Fin G.n // v ∉ D.A }),
        x = .treeIn v ∧ i = ownerParentPrunedEdge D cert hmst v.1 v.2 ∧
        let u := ownerParent D v.1 v.2
        ((∃ hu : u ∉ D.A, y = .treeIn ⟨u, hu⟩) ∨
         (u ∈ D.A ∧ y = .ord ((outerRadialParams D cert hmst).inNativeState u)))
  | .treeOutStep i =>
      ∃ (v : { v : Fin G.n // v ∉ D.A }),
        y = .treeOut v ∧ i = ownerParentPrunedEdge D cert hmst v.1 v.2 ∧
        let u := ownerParent D v.1 v.2
        ((∃ hu : u ∉ D.A, x = .treeOut ⟨u, hu⟩) ∨
         (u ∈ D.A ∧ x = .ord ((outerRadialParams D cert hmst).outNativeState u)))
  | .exitTreeOut =>
      ∃ (v : { v : Fin G.n // v ∉ D.A }),
        x = .treeOut v ∧ y = .ord ((outerRadialParams D cert hmst).outNativeState v.1)

/-- Total number of directed arcs in the augmented outer state graph is `O(m + N)`
(`≤ 8 * m + 12 * N`). -/
theorem card_augArcs_le :
    ∃ (arcs : Finset (AugState D cert hmst × AugState D cert hmst ×
        AugArcKind (outerPrunedGraph D cert hmst).m)),
      (∀ x y k, (x, y, k) ∈ arcs ↔ AugHasArc D cert hmst x y k) ∧
      arcs.card ≤ 8 * G.m + 12 * G.n := by
  let P := outerRadialParams D cert hmst
  obtain ⟨ordArcs, hord_mem, hord_card⟩ := P.card_stateArcs_le
  let ordMapped : Finset (AugState D cert hmst × AugState D cert hmst ×
      AugArcKind (outerPrunedGraph D cert hmst).m) :=
    ordArcs.image fun t => (AugState.ord t.1, AugState.ord t.2.1, AugArcKind.ord t.2.2)
  let enterArcs : Finset (AugState D cert hmst × AugState D cert hmst ×
      AugArcKind (outerPrunedGraph D cert hmst).m) :=
    ((Finset.univ : Finset (Fin G.n × Bool)).biUnion fun ⟨v, b⟩ =>
      if hv : v ∉ D.A then
        let xk : CopyKind := if b then .inNative else .inLower
        if hxv : P.isValidCopy v xk = true then
          {(AugState.ord ⟨(v, xk), hxv⟩, AugState.treeIn ⟨v, hv⟩, AugArcKind.enterTreeIn)}
        else ∅
      else ∅)
  let inStepArcs : Finset (AugState D cert hmst × AugState D cert hmst ×
      AugArcKind (outerPrunedGraph D cert hmst).m) :=
    ((Finset.univ : Finset { v : Fin G.n // v ∉ D.A }).image fun v =>
      let u := ownerParent D v.1 v.2
      let y : AugState D cert hmst :=
        if hu : u ∉ D.A then .treeIn ⟨u, hu⟩ else .ord (P.inNativeState u)
      (AugState.treeIn v, y, AugArcKind.treeInStep (ownerParentPrunedEdge D cert hmst v.1 v.2)))
  let outStepArcs : Finset (AugState D cert hmst × AugState D cert hmst ×
      AugArcKind (outerPrunedGraph D cert hmst).m) :=
    ((Finset.univ : Finset { v : Fin G.n // v ∉ D.A }).image fun v =>
      let u := ownerParent D v.1 v.2
      let x : AugState D cert hmst :=
        if hu : u ∉ D.A then .treeOut ⟨u, hu⟩ else .ord (P.outNativeState u)
      (x, AugState.treeOut v, AugArcKind.treeOutStep (ownerParentPrunedEdge D cert hmst v.1 v.2)))
  let exitArcs : Finset (AugState D cert hmst × AugState D cert hmst ×
      AugArcKind (outerPrunedGraph D cert hmst).m) :=
    ((Finset.univ : Finset { v : Fin G.n // v ∉ D.A }).image fun v =>
      (AugState.treeOut v, AugState.ord (P.outNativeState v.1), AugArcKind.exitTreeOut))
  refine ⟨ordMapped ∪ enterArcs ∪ inStepArcs ∪ outStepArcs ∪ exitArcs, ?_, ?_⟩
  · intro x y k
    simp only [Finset.mem_union]
    constructor
    · rintro ((((ho | he) | hi) | ho2) | hx)
      · obtain ⟨⟨ox, oy, k'⟩, hmem, heq⟩ := Finset.mem_image.mp ho
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        exact ⟨ox, oy, rfl, rfl, (hord_mem ox oy k').mp hmem⟩
      · simp only [enterArcs, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
        obtain ⟨⟨v, b⟩, hmem⟩ := he
        dsimp only at hmem
        by_cases hv : v ∉ D.A
        · rw [dite_eq_left_of_eq_true (eq_true hv)] at hmem
          by_cases hxv : P.isValidCopy v (if b = true then CopyKind.inNative else CopyKind.inLower) = true
          · rw [dite_eq_left_of_eq_true (eq_true hxv), Finset.mem_singleton] at hmem
            rcases Prod.mk.inj hmem with ⟨rfl, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            refine ⟨⟨(v, if b then .inNative else .inLower), hxv⟩, ⟨v, hv⟩, rfl, rfl, rfl, ?_⟩
            cases b <;> rfl
          · rw [dite_eq_right_of_eq_false (eq_false hxv)] at hmem; exact absurd hmem (Finset.notMem_empty _)
        · rw [dite_eq_right_of_eq_false (eq_false hv)] at hmem; exact absurd hmem (Finset.notMem_empty _)
      · obtain ⟨v, _, heq⟩ := Finset.mem_image.mp hi
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        refine ⟨v, rfl, rfl, ?_⟩
        by_cases hu : ownerParent D v.1 v.2 ∉ D.A
        · left; refine ⟨hu, ?_⟩; exact dite_eq_left_of_eq_true (eq_true hu)
        · right; push Not at hu; refine ⟨hu, ?_⟩
          exact dite_eq_right_of_eq_false (eq_false (not_not.mpr hu))
      · obtain ⟨v, _, heq⟩ := Finset.mem_image.mp ho2
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        refine ⟨v, rfl, rfl, ?_⟩
        by_cases hu : ownerParent D v.1 v.2 ∉ D.A
        · left; refine ⟨hu, ?_⟩; exact dite_eq_left_of_eq_true (eq_true hu)
        · right; push Not at hu; refine ⟨hu, ?_⟩
          exact dite_eq_right_of_eq_false (eq_false (not_not.mpr hu))
      · obtain ⟨v, _, heq⟩ := Finset.mem_image.mp hx
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        exact ⟨v, rfl, rfl⟩
    · intro harc
      cases k with
      | ord k' =>
        obtain ⟨ox, oy, rfl, rfl, h⟩ := harc
        left; left; left; left
        exact Finset.mem_image.mpr ⟨(ox, oy, k'), (hord_mem ox oy k').mpr h, rfl⟩
      | enterTreeIn =>
        obtain ⟨ox, v, rfl, rfl, hphys, hxin⟩ := harc
        left; left; left; right
        simp only [enterArcs, Finset.mem_biUnion, Finset.mem_univ, true_and]
        have hb : ∃ b : Bool, ox.1.2 = if b then .inNative else .inLower := by
          cases hk : ox.1.2 with
          | inNative => exact ⟨true, rfl⟩
          | inLower => exact ⟨false, rfl⟩
          | outNative => simp [RadialParams.stateIsInward, hk, CopyKind.isInward] at hxin
          | outUpper => simp [RadialParams.stateIsInward, hk, CopyKind.isInward] at hxin
        obtain ⟨b, hb_eq⟩ := hb
        refine ⟨(v.1, b), ?_⟩
        dsimp only
        have hxv : P.isValidCopy v.1 (if b then .inNative else .inLower) = true := by
          rw [← hphys, ← hb_eq]; exact ox.2
        rw [dite_eq_left_of_eq_true (eq_true v.2), dite_eq_left_of_eq_true (eq_true hxv), Finset.mem_singleton]
        refine Prod.ext ?_ (Prod.ext rfl rfl)
        exact congrArg AugState.ord (Subtype.ext (Prod.ext hphys hb_eq))
      | treeInStep i =>
        obtain ⟨v, rfl, rfl, hor⟩ := harc
        left; left; right
        refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
        dsimp only
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
        · exact dite_eq_left_of_eq_true (eq_true hu)
        · exact dite_eq_right_of_eq_false (eq_false (not_not.mpr hu))
      | treeOutStep i =>
        obtain ⟨v, rfl, rfl, hor⟩ := harc
        left; right
        refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
        dsimp only
        refine Prod.ext ?_ (Prod.ext rfl rfl)
        rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
        · exact dite_eq_left_of_eq_true (eq_true hu)
        · exact dite_eq_right_of_eq_false (eq_false (not_not.mpr hu))
      | exitTreeOut =>
        obtain ⟨v, rfl, rfl⟩ := harc
        right
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  · have hsub_card : Fintype.card { v : Fin G.n // v ∉ D.A } ≤ G.n :=
      (Fintype.card_subtype_le _).trans (by simp)
    have h1 : ordMapped.card ≤ 8 * G.m + 2 * G.n := by
      have hm := outerPrunedGraph_m_le D cert hmst
      have hn : (outerPrunedGraph D cert hmst).n = G.n := rfl
      exact (Finset.card_image_le).trans (by omega)
    have h2 : enterArcs.card ≤ 2 * G.n := by
      calc enterArcs.card
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin G.n × Bool)),
              (if hv : p.1 ∉ D.A then
                if hxv : P.isValidCopy p.1 (if p.2 then .inNative else .inLower) = true then
                  ({(AugState.ord ⟨(p.1, if p.2 then .inNative else .inLower), hxv⟩,
                     AugState.treeIn ⟨p.1, hv⟩, AugArcKind.enterTreeIn)} :
                     Finset (AugState D cert hmst × AugState D cert hmst ×
                       AugArcKind (outerPrunedGraph D cert hmst).m))
                else ∅
              else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin G.n × Bool)), 1 := by
            apply Finset.sum_le_sum; intro p _; split_ifs <;> simp
        _ = 2 * G.n := by simp [Fintype.card_prod, mul_comm]
    have h3 : inStepArcs.card ≤ G.n := (Finset.card_image_le).trans (by simp)
    have h4 : outStepArcs.card ≤ G.n := (Finset.card_image_le).trans (by simp)
    have h5 : exitArcs.card ≤ G.n := (Finset.card_image_le).trans (by simp)
    have hu1 := Finset.card_union_le (ordMapped ∪ enterArcs ∪ inStepArcs ∪ outStepArcs) exitArcs
    have hu2 := Finset.card_union_le (ordMapped ∪ enterArcs ∪ inStepArcs) outStepArcs
    have hu3 := Finset.card_union_le (ordMapped ∪ enterArcs) inStepArcs
    have hu4 := Finset.card_union_le ordMapped enterArcs
    omega

/-- Directed walks in the augmented outer state graph. -/
inductive AugStateWalk (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) : AugState D cert hmst → AugState D cert hmst → Type
  | nil (x : AugState D cert hmst) : AugStateWalk D cert hmst x x
  | cons {x y z : AugState D cert hmst} (k : AugArcKind (outerPrunedGraph D cert hmst).m)
      (h : AugHasArc D cert hmst x y k) (rest : AugStateWalk D cert hmst y z) :
      AugStateWalk D cert hmst x z

namespace AugStateWalk

variable {D cert hmst}

def edges : ∀ {x y : AugState D cert hmst}, AugStateWalk D cert hmst x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.edges + 1

noncomputable def len : ∀ {x y : AugState D cert hmst}, AugStateWalk D cert hmst x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons k _ rest => augArcLen D cert hmst k + rest.len

noncomputable def maxArcLen : ∀ {x y : AugState D cert hmst}, AugStateWalk D cert hmst x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons k _ rest => max (augArcLen D cert hmst k) rest.maxArcLen

def isMacroFree : ∀ {x y : AugState D cert hmst}, AugStateWalk D cert hmst x y → Prop
  | _, _, .nil _ => True
  | _, _, .cons k _ rest => k.isMacro = false ∧ rest.isMacroFree

def append : ∀ {x y z : AugState D cert hmst},
    AugStateWalk D cert hmst x y → AugStateWalk D cert hmst y z → AugStateWalk D cert hmst x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons k h rest, q => .cons k h (rest.append q)

def support : ∀ {x y : AugState D cert hmst},
    AugStateWalk D cert hmst x y → List (AugState D cert hmst)
  | _, _, .nil x => [x]
  | x, _, .cons _ _ rest => x :: rest.support

def arcList : ∀ {x y : AugState D cert hmst},
    AugStateWalk D cert hmst x y → List (AugArcKind (outerPrunedGraph D cert hmst).m)
  | _, _, .nil _ => []
  | _, _, .cons k _ rest => k :: rest.arcList

theorem len_nonneg : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y), 0 ≤ q.len
  | _, _, .nil _ => le_refl 0
  | _, _, .cons k _ rest => add_nonneg (augArcLen_nonneg D cert hmst k) rest.len_nonneg

theorem maxArcLen_nonneg : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y),
    0 ≤ q.maxArcLen
  | _, _, .nil _ => le_refl 0
  | _, _, .cons k _ _ => le_trans (augArcLen_nonneg D cert hmst k) (le_max_left _ _)

theorem len_append : ∀ {x y z : AugState D cert hmst}
    (p : AugStateWalk D cert hmst x y) (q : AugStateWalk D cert hmst y z),
    (p.append q).len = p.len + q.len
  | _, _, _, .nil _, q => by simp [append, len]
  | _, _, _, .cons k _ rest, q => by simp [append, len, rest.len_append q, add_assoc]

theorem maxArcLen_append : ∀ {x y z : AugState D cert hmst}
    (p : AugStateWalk D cert hmst x y) (q : AugStateWalk D cert hmst y z),
    (p.append q).maxArcLen = max p.maxArcLen q.maxArcLen
  | _, _, _, .nil _, q => by simp [append, maxArcLen, max_eq_right q.maxArcLen_nonneg]
  | _, _, _, .cons k _ rest, q => by simp [append, maxArcLen, rest.maxArcLen_append q, max_assoc]

theorem isMacroFree_append : ∀ {x y z : AugState D cert hmst}
    (p : AugStateWalk D cert hmst x y) (q : AugStateWalk D cert hmst y z),
    (p.append q).isMacroFree ↔ p.isMacroFree ∧ q.isMacroFree
  | _, _, _, .nil _, _ => by simp [append, isMacroFree]
  | _, _, _, .cons _ _ rest, q => by simp [append, isMacroFree, rest.isMacroFree_append q, and_assoc]

theorem head_mem_support {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y) :
    x ∈ q.support := by
  cases q <;> simp [support]

theorem last_mem_support : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y),
    y ∈ q.support
  | _, _, .nil _ => by simp [support]
  | _, _, .cons _ _ rest => List.mem_cons_of_mem _ rest.last_mem_support

theorem support_length : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y),
    q.support.length = q.edges + 1
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [support, edges, rest.support_length]

theorem arcList_length : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y),
    q.arcList.length = q.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [arcList, edges, rest.arcList_length]

theorem maxArcLen_eq_foldr : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y),
    q.maxArcLen = q.arcList.foldr (fun k acc => max (augArcLen D cert hmst k) acc) 0
  | _, _, .nil _ => rfl
  | _, _, .cons k _ rest => by simp [maxArcLen, arcList, rest.maxArcLen_eq_foldr]

theorem nodup_edges_lt {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y)
    (hnd : q.support.Nodup) : q.edges < Fintype.card (AugState D cert hmst) := by
  have h1 := hnd.length_le_card
  rw [q.support_length] at h1
  omega

noncomputable def suffixFrom : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y)
    (z : AugState D cert hmst), z ∈ q.support → AugStateWalk D cert hmst z y
  | x, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz; subst hz; exact .nil z
  | x, _, .cons k h rest, z, hz =>
    if hzx : z = x then hzx ▸ .cons k h rest
    else rest.suffixFrom z ((List.mem_cons.mp hz).resolve_left hzx)

theorem suffixFrom_nodup : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y)
    (z : AugState D cert hmst) (hz : z ∈ q.support),
    q.support.Nodup → (q.suffixFrom z hz).support.Nodup
  | x, _, .nil _, z, hz, hn => by
    simp only [support, List.mem_singleton] at hz; subst hz; exact hn
  | x, _, .cons _ _ rest, z, hz, hn => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact hn
    · exact rest.suffixFrom_nodup z _ (List.nodup_cons.mp hn).2

theorem suffixFrom_maxArcLen_le : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y)
    (z : AugState D cert hmst) (hz : z ∈ q.support),
    (q.suffixFrom z hz).maxArcLen ≤ q.maxArcLen
  | x, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz; subst hz; exact le_refl 0
  | x, _, .cons _ _ rest, z, hz => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · exact le_trans (rest.suffixFrom_maxArcLen_le z _) (le_max_right _ _)

theorem suffixFrom_isMacroFree : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y)
    (z : AugState D cert hmst) (hz : z ∈ q.support),
    q.isMacroFree → (q.suffixFrom z hz).isMacroFree
  | x, _, .nil _, z, hz, _ => by
    simp only [support, List.mem_singleton] at hz; subst hz; trivial
  | x, _, .cons _ _ rest, z, hz, hmf => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact hmf
    · exact rest.suffixFrom_isMacroFree z _ hmf.2

/-- Cycle deletion on directed augmented state walks. -/
noncomputable def toPath : ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y),
    { r : AugStateWalk D cert hmst x y // r.support.Nodup ∧ r.maxArcLen ≤ q.maxArcLen ∧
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
       max_le_max_left (augArcLen D cert hmst k) hmax,
       fun hq => ⟨hq.1, hmf hq.2⟩⟩

/-- Physical projection of a single augmented arc: every augmented arc projects to a physical
walk in `G` of the exact same length (no underestimates). -/
noncomputable def projectArc {x y : AugState D cert hmst}
    {k : AugArcKind (outerPrunedGraph D cert hmst).m} (h : AugHasArc D cert hmst x y k) :
    { w : G.toMultigraph.Walk (augPhys D cert hmst x) (augPhys D cert hmst y) //
      w.len = augArcLen D cert hmst k } := by
  let P := outerRadialParams D cert hmst
  cases k with
  | ord k' =>
    have hex : ∃ (ox oy : RadialParams.StateVertex P),
        x = .ord ox ∧ y = .ord oy ∧ P.HasArc ox oy k' := h
    let ox := hex.choose
    let oy := hex.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec
    have hx : augPhys D cert hmst x = P.statePhys ox := by rw [hspec.1]; rfl
    have hy : augPhys D cert hmst y = P.statePhys oy := by rw [hspec.2.1]; rfl
    let q : P.StateWalk ox oy := .cons k' hspec.2.2 (.nil oy)
    let wG : G.toMultigraph.Walk (P.statePhys ox) (P.statePhys oy) :=
      outerPrunedWalkToOrig D cert hmst q.project
    refine ⟨walkCast (H := G.toMultigraph) hx.symm hy.symm wG, ?_⟩
    have h1 : (walkCast (H := G.toMultigraph) hx.symm hy.symm wG).len = wG.len :=
      walkCast_len (H := G.toMultigraph) hx.symm hy.symm wG
    have h2 : wG.len = q.project.len := outerPrunedWalkToOrig_len D cert hmst q.project
    have h3 : q.project.len = q.len := q.project_len
    have h4 : q.len = P.arcLen k' := by change P.arcLen k' + 0 = P.arcLen k'; ring
    change (walkCast (H := G.toMultigraph) hx.symm hy.symm wG).len = P.arcLen k'
    linarith
  | enterTreeIn =>
    have hphys : augPhys D cert hmst x = augPhys D cert hmst y := by
      obtain ⟨ox, v, rfl, rfl, hp, _⟩ := h; exact hp
    exact ⟨walkCast rfl hphys (.nil _), by rw [walkCast_len]; rfl⟩
  | treeInStep i =>
    have hstep : ∃ e : Fin G.m, G.toMultigraph.EdgeStep (augPhys D cert hmst x)
        (augPhys D cert hmst y) e ∧ G.w e = augArcLen D cert hmst (.treeInStep i) := by
      obtain ⟨v, rfl, rfl, hor⟩ := h
      refine ⟨ownerParentEdge D v.1 v.2, ?_, (ownerParentPrunedEdge_w D cert hmst v.2).symm⟩
      rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ <;> exact (ownerParentEdge_spec D v.2).2.1
    refine ⟨.cons hstep.choose hstep.choose_spec.1 (.nil _), ?_⟩
    simp [Multigraph.Walk.len, hstep.choose_spec.2]
  | treeOutStep i =>
    have hstep : ∃ e : Fin G.m, G.toMultigraph.EdgeStep (augPhys D cert hmst x)
        (augPhys D cert hmst y) e ∧ G.w e = augArcLen D cert hmst (.treeOutStep i) := by
      obtain ⟨v, rfl, rfl, hor⟩ := h
      refine ⟨ownerParentEdge D v.1 v.2, ?_, (ownerParentPrunedEdge_w D cert hmst v.2).symm⟩
      rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ <;>
        exact G.toMultigraph.edgeStep_symm (ownerParentEdge_spec D v.2).2.1
    refine ⟨.cons hstep.choose hstep.choose_spec.1 (.nil _), ?_⟩
    simp [Multigraph.Walk.len, hstep.choose_spec.2]
  | exitTreeOut =>
    have hphys : augPhys D cert hmst x = augPhys D cert hmst y := by
      obtain ⟨v, rfl, rfl⟩ := h; rfl
    exact ⟨walkCast rfl hphys (.nil _), by rw [walkCast_len]; rfl⟩

/-- Project an augmented outer state walk to a physical walk in `G` of the exact same length
(no distance underestimates). -/
noncomputable def project :
    ∀ {x y : AugState D cert hmst}, AugStateWalk D cert hmst x y →
      G.toMultigraph.Walk (augPhys D cert hmst x) (augPhys D cert hmst y)
  | _, _, .nil x => .nil (augPhys D cert hmst x)
  | _, _, .cons _ h rest => (projectArc h).1.append rest.project

theorem project_len :
    ∀ {x y : AugState D cert hmst} (q : AugStateWalk D cert hmst x y),
      q.project.len = q.len
  | _, _, .nil _ => rfl
  | _, _, .cons k h rest => by
    change ((projectArc h).1.append rest.project).len = augArcLen D cert hmst k + rest.len
    rw [Multigraph.Walk.len_append, (projectArc h).2, project_len rest]

end AugStateWalk

/-- Embed any ordinary `StateWalk` into `AugStateWalk` preserving length, bottleneck, and
macro-freeness. -/
def ordWalkToAug :
    ∀ {x y : RadialParams.StateVertex (outerRadialParams D cert hmst)},
      (outerRadialParams D cert hmst).StateWalk x y →
      AugStateWalk D cert hmst (.ord x) (.ord y)
  | _, _, .nil x => .nil (.ord x)
  | _, _, .cons k h rest => .cons (.ord k) ⟨_, _, rfl, rfl, h⟩ (ordWalkToAug rest)

theorem ordWalkToAug_len :
    ∀ {x y : RadialParams.StateVertex (outerRadialParams D cert hmst)}
      (q : (outerRadialParams D cert hmst).StateWalk x y),
      (ordWalkToAug D cert hmst q).len = q.len
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by
    simp [ordWalkToAug, AugStateWalk.len, RadialParams.StateWalk.len, augArcLen,
      ordWalkToAug_len rest]

theorem ordWalkToAug_maxArcLen :
    ∀ {x y : RadialParams.StateVertex (outerRadialParams D cert hmst)}
      (q : (outerRadialParams D cert hmst).StateWalk x y),
      (ordWalkToAug D cert hmst q).maxArcLen = q.maxArcLen
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by
    simp [ordWalkToAug, AugStateWalk.maxArcLen, RadialParams.StateWalk.maxArcLen, augArcLen,
      ordWalkToAug_maxArcLen rest]

theorem ordWalkToAug_isMacroFree :
    ∀ {x y : RadialParams.StateVertex (outerRadialParams D cert hmst)}
      (q : (outerRadialParams D cert hmst).StateWalk x y),
      (ordWalkToAug D cert hmst q).isMacroFree ↔ q.isMacroFree
  | _, _, .nil _ => Iff.rfl
  | _, _, .cons _ _ rest => by
    simp [ordWalkToAug, AugStateWalk.isMacroFree, RadialParams.StateWalk.isMacroFree,
      AugArcKind.isMacro, ordWalkToAug_isMacroFree rest]

/-- **Augmented Geodesic Realization & No Underestimates**:
every physical geodesic in `G` has an equal-length `AugStateWalk` from `.ord (inNativeState s)`,
and every `AugStateWalk` from `.ord (inNativeState s)` to any copy of `t` has length `≥ G.dist s t`. -/
theorem outer_augmented_geodesic_lift :
    let P := outerRadialParams D cert hmst
    (∀ (s t : Fin G.n) (p : G.toMultigraph.Walk s t),
      (∀ q : G.toMultigraph.Walk s t, p.len ≤ q.len) →
      ∃ z : AugState D cert hmst, augPhys D cert hmst z = t ∧
        ∃ q : AugStateWalk D cert hmst (.ord (P.inNativeState s)) z, q.len = p.len) ∧
    (∀ (s t : Fin G.n) (z : AugState D cert hmst), augPhys D cert hmst z = t →
      ∀ q : AugStateWalk D cert hmst (.ord (P.inNativeState s)) z,
        G.toMultigraph.dist s t ≤ (q.len : WithTop ℝ)) := by
  let P := outerRadialParams D cert hmst
  refine ⟨?_, ?_⟩
  · intro s t p hgeo
    obtain ⟨z, hpt, q, hqlen⟩ := (outer_ordinary_lift D cert hmst).1 s t p hgeo
    exact ⟨.ord z, hpt, ordWalkToAug D cert hmst q, (ordWalkToAug_len D cert hmst q).trans hqlen⟩
  · intro s t z hpt q
    have hp := G.toMultigraph.dist_le_walk q.project
    rw [q.project_len] at hp
    change G.toMultigraph.dist s (augPhys D cert hmst z) ≤ (q.len : WithTop ℝ) at hp
    rw [hpt] at hp
    exact hp

/-! ### Augmented Blocks and Acyclicity of the Macro-Free Block Quotient (Lemma 8.1) -/

/-- Two augmented states lie in the same block iff they are ordinary states in the same
ordinary intrastate block, or the exact same special singleton state. -/
def AugInSameBlock : AugState D cert hmst → AugState D cert hmst → Prop :=
  Relation.ReflTransGen (fun x y =>
    ∃ (ox oy : RadialParams.StateVertex (outerRadialParams D cert hmst))
      (i : Fin (outerPrunedGraph D cert hmst).m),
      x = .ord ox ∧ y = .ord oy ∧ (outerRadialParams D cert hmst).HasArc ox oy (.intrastate i))

theorem augInSameBlock_refl (x : AugState D cert hmst) : AugInSameBlock D cert hmst x x :=
  Relation.ReflTransGen.refl

theorem augInSameBlock_symm {x y : AugState D cert hmst}
    (h : AugInSameBlock D cert hmst x y) : AugInSameBlock D cert hmst y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨ox, oy, i, rfl, rfl, hi⟩ := hstep
    exact Relation.ReflTransGen.head ⟨oy, ox, i, rfl, rfl, (outerRadialParams D cert hmst).hasArc_intrastate_symm hi⟩ ih

theorem augInSameBlock_trans {x y z : AugState D cert hmst}
    (h1 : AugInSameBlock D cert hmst x y) (h2 : AugInSameBlock D cert hmst y z) :
    AugInSameBlock D cert hmst x z :=
  Relation.ReflTransGen.trans h1 h2

/-- Every special inward/outward owner-tree state is a singleton block. -/
theorem special_treeIn_singleton_block (v : { v : Fin G.n // v ∉ D.A }) (y : AugState D cert hmst) :
    AugInSameBlock D cert hmst (.treeIn v) y ↔ y = .treeIn v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨ox, _, _, hEq, _, _⟩ := hstep
      rw [ih] at hEq; cases hEq
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem special_treeOut_singleton_block (v : { v : Fin G.n // v ∉ D.A }) (y : AugState D cert hmst) :
    AugInSameBlock D cert hmst (.treeOut v) y ↔ y = .treeOut v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨ox, _, _, hEq, _, _⟩ := hstep
      rw [ih] at hEq; cases hEq
  · rintro rfl; exact Relation.ReflTransGen.refl

/-- Augmented 6-phase rank `∈ {0, 1, 2, 3, 4, 5}`:
`0` positive ordinary inward, `1` inward tree (`treeIn`), `2` pivot ordinary inward,
`3` pivot ordinary outward, `4` outward tree (`treeOut`), `5` positive ordinary outward. -/
noncomputable def augPhase : AugState D cert hmst → ℕ
  | .ord z =>
      let P := outerRadialParams D cert hmst
      if P.stateIsInward z = true then
        if P.statePhys z ∈ P.pivots then 2 else 0
      else
        if P.statePhys z ∈ P.pivots then 3 else 5
  | .treeIn _ => 1
  | .treeOut _ => 4

/-- Augmented signed secondary score within each phase:
`-stateBottom` on phase `0`, `-ownerDepth` on phase `1`, `0` on phases `2, 3`,
`+ownerDepth` on phase `4`, `+stateBottom` on phase `5`. -/
noncomputable def augScore : AugState D cert hmst → ℝ
  | .ord z => (outerRadialParams D cert hmst).stateSignedBottom z
  | .treeIn v => -((ownerDepth D v.1 : ℕ) : ℝ)
  | .treeOut v => ((ownerDepth D v.1 : ℕ) : ℝ)

/-- Strict lexicographic DAG potential on augmented states. -/
noncomputable def augPot (z : AugState D cert hmst) : ℕ × ℝ :=
  (augPhase D cert hmst z, augScore D cert hmst z)

theorem augPhase_ord_map (z : RadialParams.StateVertex (outerRadialParams D cert hmst)) :
    augPhase D cert hmst (.ord z) =
      match (outerRadialParams D cert hmst).statePhase z with
      | 0 => 0
      | 1 => 2
      | 2 => 3
      | _ => 5 := by
  dsimp only [augPhase, RadialParams.statePhase]
  split_ifs <;> rfl

theorem augPhase_le_five (z : AugState D cert hmst) : augPhase D cert hmst z ≤ 5 := by
  cases z with
  | ord oz => simp only [augPhase]; split_ifs <;> omega
  | treeIn _ => simp [augPhase]
  | treeOut _ => simp [augPhase]

/-- Every ordinary intrastate arc preserves `augPot`. -/
theorem augIntrastate_preserves_pot {x y : AugState D cert hmst}
    {i : Fin (outerPrunedGraph D cert hmst).m}
    (h : AugHasArc D cert hmst x y (.ord (.intrastate i))) :
    augPot D cert hmst x = augPot D cert hmst y := by
  obtain ⟨ox, oy, rfl, rfl, hi⟩ := h
  have hp := (outerRadialParams D cert hmst).intrastate_preserves_pot hi
  have hph : (outerRadialParams D cert hmst).statePhase ox =
      (outerRadialParams D cert hmst).statePhase oy := congrArg Prod.fst hp
  have hsb : (outerRadialParams D cert hmst).stateSignedBottom ox =
      (outerRadialParams D cert hmst).stateSignedBottom oy := congrArg Prod.snd hp
  apply Prod.ext
  · simp only [augPot, augPhase_ord_map, hph]
  · exact hsb

theorem augInSameBlock_preserves_pot {x y : AugState D cert hmst}
    (h : AugInSameBlock D cert hmst x y) :
    augPot D cert hmst x = augPot D cert hmst y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨ox, oy, i, rfl, rfl, hi⟩ := hstep
    exact ih.trans (augIntrastate_preserves_pot D cert hmst ⟨ox, oy, rfl, rfl, hi⟩)

/-- Every macro-free non-intrastate augmented arc strictly increases `augPot`. -/
theorem augMacroFree_nonIntrastate_pot_lt {x y : AugState D cert hmst}
    {k : AugArcKind (outerPrunedGraph D cert hmst).m}
    (h : AugHasArc D cert hmst x y k) (hnm : k.isMacro = false) (hni : k.isIntrastate = false) :
    RadialParams.LexLt (augPot D cert hmst x) (augPot D cert hmst y) := by
  let P := outerRadialParams D cert hmst
  cases k with
  | ord k' =>
    obtain ⟨ox, oy, rfl, rfl, hk'⟩ := h
    have hlt := P.macroFree_nonIntrastate_pot_lt hk' hnm hni
    rcases hlt with hph | ⟨hph, hsb⟩
    · left
      change augPhase D cert hmst (.ord ox) < augPhase D cert hmst (.ord oy)
      rw [augPhase_ord_map, augPhase_ord_map]
      have hox : P.statePhase ox ≤ 3 := by unfold RadialParams.statePhase; split_ifs <;> omega
      have hoy : P.statePhase oy ≤ 3 := by unfold RadialParams.statePhase; split_ifs <;> omega
      change P.statePhase ox < P.statePhase oy at hph
      have hmono : ∀ a c : ℕ, a < c → c ≤ 3 →
          (match a with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 5) <
          (match c with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 5) := by
        intro a c hlt hc
        have ha : a ≤ 3 := by omega
        interval_cases a <;> interval_cases c <;> first | omega | decide
      exact hmono (P.statePhase ox) (P.statePhase oy) hph hoy
    · right
      refine ⟨?_, hsb⟩
      change P.statePhase ox = P.statePhase oy at hph
      change augPhase D cert hmst (.ord ox) = augPhase D cert hmst (.ord oy)
      rw [augPhase_ord_map, augPhase_ord_map, hph]
  | enterTreeIn =>
    obtain ⟨ox, v, rfl, rfl, hphys, hxin⟩ := h
    left
    change augPhase D cert hmst (.ord ox) < 1
    have hnotP : P.statePhys ox ∉ P.pivots := by rw [hphys]; exact v.2
    simp only [augPhase, P, hxin, hnotP, ↓reduceIte]; omega
  | treeInStep i =>
    obtain ⟨v, rfl, rfl, hor⟩ := h
    have hdep := (ownerParentEdge_spec D v.2).2.2.2.1
    set u : Fin G.n := ownerParent D v.1 v.2
    rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · right
      refine ⟨rfl, ?_⟩
      change -((ownerDepth D v.1 : ℕ) : ℝ) < -((ownerDepth D u : ℕ) : ℝ)
      have hcast : ((ownerDepth D u : ℕ) : ℝ) < ((ownerDepth D v.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ownerDepth D u < ownerDepth D v.1)
      linarith
    · left
      change 1 < augPhase D cert hmst (.ord (P.inNativeState u))
      have hin : P.stateIsInward (P.inNativeState u) = true := rfl
      have hpiv : P.statePhys (P.inNativeState u) ∈ P.pivots := hu
      simp only [augPhase, P, hin, hpiv, ↓reduceIte]; omega
  | treeOutStep i =>
    obtain ⟨v, rfl, rfl, hor⟩ := h
    have hdep := (ownerParentEdge_spec D v.2).2.2.2.1
    set u : Fin G.n := ownerParent D v.1 v.2
    rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · right
      refine ⟨rfl, ?_⟩
      change ((ownerDepth D u : ℕ) : ℝ) < ((ownerDepth D v.1 : ℕ) : ℝ)
      exact_mod_cast (by omega : ownerDepth D u < ownerDepth D v.1)
    · left
      change augPhase D cert hmst (.ord (P.outNativeState u)) < 4
      have hin : P.stateIsInward (P.outNativeState u) = false := rfl
      have hpiv : P.statePhys (P.outNativeState u) ∈ P.pivots := hu
      simp only [augPhase, P, hin, hpiv, Bool.false_eq_true, ↓reduceIte]; omega
  | exitTreeOut =>
    obtain ⟨v, rfl, rfl⟩ := h
    left
    change 4 < augPhase D cert hmst (.ord (P.outNativeState v.1))
    have hin : P.stateIsInward (P.outNativeState v.1) = false := rfl
    have hnotP : P.statePhys (P.outNativeState v.1) ∉ P.pivots := v.2
    simp only [augPhase, P, hin, hnotP, Bool.false_eq_true, ↓reduceIte]; omega

/-- Along any macro-free augmented state walk `q : x → y`, `augPot x ≤ augPot y`. -/
theorem augMacroFree_walk_pot_le {x y : AugState D cert hmst}
    (q : AugStateWalk D cert hmst x y) (hmf : q.isMacroFree) :
    augPot D cert hmst x = augPot D cert hmst y ∨
      RadialParams.LexLt (augPot D cert hmst x) (augPot D cert hmst y) := by
  induction q with
  | nil _ => exact Or.inl rfl
  | cons k harc rest ih =>
    rename_i x₀ y₀ z₀
    have h1 : augPot D cert hmst x₀ = augPot D cert hmst y₀ ∨
        RadialParams.LexLt (augPot D cert hmst x₀) (augPot D cert hmst y₀) := by
      by_cases hint : k.isIntrastate = true
      · cases k with
        | ord k' =>
          cases k' with
          | intrastate i => exact Or.inl (augIntrastate_preserves_pot D cert hmst harc)
          | _ => simp [AugArcKind.isIntrastate, ArcKind.isIntrastate] at hint
        | _ => simp [AugArcKind.isIntrastate] at hint
      · exact Or.inr (augMacroFree_nonIntrastate_pot_lt D cert hmst harc hmf.1 (Bool.eq_false_iff.mpr hint))
    rcases h1 with heq | hlt
    · rcases ih hmf.2 with heq2 | hlt2
      · exact Or.inl (heq.trans heq2)
      · exact Or.inr (heq ▸ hlt2)
    · rcases ih hmf.2 with heq2 | hlt2
      · exact Or.inr (heq2 ▸ hlt)
      · exact Or.inr (RadialParams.lexLt_trans hlt hlt2)

/-- Equivalence relation of augmented blocks (ordinary bidirectional blocks + singleton special
states). -/
def augBlockSetoid : Setoid (AugState D cert hmst) where
  r := AugInSameBlock D cert hmst
  iseqv := ⟨augInSameBlock_refl D cert hmst, augInSameBlock_symm D cert hmst,
    augInSameBlock_trans D cert hmst⟩

noncomputable def augNumBlocks : ℕ :=
  Fintype.card (Quotient (augBlockSetoid D cert hmst))

noncomputable def augBlockEquiv :
    Quotient (augBlockSetoid D cert hmst) ≃ Fin (augNumBlocks D cert hmst) :=
  Fintype.equivFin (Quotient (augBlockSetoid D cert hmst))

noncomputable def augBlockOf (z : AugState D cert hmst) : Fin (augNumBlocks D cert hmst) :=
  augBlockEquiv D cert hmst (Quotient.mk (augBlockSetoid D cert hmst) z)

theorem augBlockOf_eq_iff (x y : AugState D cert hmst) :
    augBlockOf D cert hmst x = augBlockOf D cert hmst y ↔ AugInSameBlock D cert hmst x y := by
  unfold augBlockOf
  rw [(augBlockEquiv D cert hmst).apply_eq_iff_eq, Quotient.eq]
  rfl

noncomputable def augBlockPot (B : Fin (augNumBlocks D cert hmst)) : ℕ × ℝ :=
  Quotient.lift (augPot D cert hmst) (fun _ _ h => augInSameBlock_preserves_pot D cert hmst h)
    ((augBlockEquiv D cert hmst).symm B)

theorem augBlockPot_augBlockOf (z : AugState D cert hmst) :
    augBlockPot D cert hmst (augBlockOf D cert hmst z) = augPot D cert hmst z := by
  unfold augBlockPot augBlockOf
  rw [Equiv.symm_apply_apply]; rfl

/-- The macro-free block quotient `Digraph` of the augmented outer state graph. -/
noncomputable def augBlockQuotientDigraph : Digraph :=
  let adjFn : Fin (augNumBlocks D cert hmst) → List (Fin (augNumBlocks D cert hmst)) := fun B =>
    (List.finRange (augNumBlocks D cert hmst)).filter fun C =>
      decide (B ≠ C ∧ ∃ x y : AugState D cert hmst,
        ∃ k : AugArcKind (outerPrunedGraph D cert hmst).m,
          augBlockOf D cert hmst x = B ∧ augBlockOf D cert hmst y = C ∧
          AugHasArc D cert hmst x y k ∧ k.isMacro = false)
  { k := augNumBlocks D cert hmst
    l := ∑ B : Fin (augNumBlocks D cert hmst), (adjFn B).length
    adj := adjFn
    adj_sum_len := le_refl _ }

theorem mem_augBlockQuotient_adj_iff (B C : Fin (augNumBlocks D cert hmst)) :
    C ∈ (augBlockQuotientDigraph D cert hmst).adj B ↔
      B ≠ C ∧ ∃ x y : AugState D cert hmst,
        ∃ k : AugArcKind (outerPrunedGraph D cert hmst).m,
          augBlockOf D cert hmst x = B ∧ augBlockOf D cert hmst y = C ∧
          AugHasArc D cert hmst x y k ∧ k.isMacro = false := by
  change C ∈ (List.finRange (augNumBlocks D cert hmst)).filter (fun C =>
      decide (B ≠ C ∧ ∃ x y : AugState D cert hmst,
        ∃ k : AugArcKind (outerPrunedGraph D cert hmst).m,
          augBlockOf D cert hmst x = B ∧ augBlockOf D cert hmst y = C ∧
          AugHasArc D cert hmst x y k ∧ k.isMacro = false)) ↔ _
  rw [List.mem_filter]; simp

/-- **Lemma 8.1 (`lem:peak`), Augmented Macro-Free Block Quotient Acyclicity**:
every arc of the augmented macro-free block quotient strictly increases `augBlockPot`,
so `augBlockQuotientDigraph` is a DAG (`IsDAG`)! -/
theorem augmentedBlockQuotient_isDAG : (augBlockQuotientDigraph D cert hmst).IsDAG := by
  have harc_lt : ∀ B C : Fin (augBlockQuotientDigraph D cert hmst).k,
      C ∈ (augBlockQuotientDigraph D cert hmst).adj B →
      RadialParams.LexLt (augBlockPot D cert hmst B) (augBlockPot D cert hmst C) := by
    intro B C hBC
    obtain ⟨hne, x, y, k, hxB, hyC, harc, hnm⟩ :=
      (mem_augBlockQuotient_adj_iff D cert hmst B C).mp hBC
    have hni : k.isIntrastate = false := by
      cases hk : k.isIntrastate with
      | false => rfl
      | true =>
        cases k with
        | ord k' =>
          cases k' with
          | intrastate i =>
            exfalso; apply hne
            obtain ⟨ox, oy, rfl, rfl, hi⟩ := harc
            rw [← hxB, ← hyC, augBlockOf_eq_iff]
            exact Relation.ReflTransGen.single ⟨ox, oy, i, rfl, rfl, hi⟩
          | _ => simp [AugArcKind.isIntrastate, ArcKind.isIntrastate] at hk
        | _ => simp [AugArcKind.isIntrastate] at hk
    rw [← hxB, ← hyC, augBlockPot_augBlockOf, augBlockPot_augBlockOf]
    exact augMacroFree_nonIntrastate_pot_lt D cert hmst harc hnm hni
  have hwalk_lt : ∀ {B C : Fin (augBlockQuotientDigraph D cert hmst).k}
      (p : (augBlockQuotientDigraph D cert hmst).Walk B C),
      0 < p.edges →
      RadialParams.LexLt (augBlockPot D cert hmst B) (augBlockPot D cert hmst C) := by
    intro B C p hp
    induction p with
    | nil _ => simp [Digraph.Walk.edges] at hp
    | cons h rest ih =>
      have h1 := harc_lt _ _ h
      cases rest with
      | nil _ => exact h1
      | cons _ _ => exact RadialParams.lexLt_trans h1 (ih (by simp [Digraph.Walk.edges]))
  intro B p
  by_contra hne
  have hpos : 0 < p.edges := by omega
  exact RadialParams.lexLt_irrefl (augBlockPot D cert hmst B) (hwalk_lt p hpos)

end AugmentedOuterStateGraph

/-! ## Section 1: Packaging `AugState` as a `StateGraph G.toMultigraph` -/

section OuterStateGraphPkg

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Equivalence between `AugState` and `Fin (card AugState)`. -/
noncomputable def outerStateEquiv :
    AugState D cert hmst ≃ Fin (Fintype.card (AugState D cert hmst)) := by
  classical exact Fintype.equivFin _

/-- Duplicate-free list of all directed arcs in the augmented outer state graph. -/
noncomputable def outerArcList :
    List (AugState D cert hmst × AugState D cert hmst ×
          AugArcKind (outerPrunedGraph D cert hmst).m) :=
  (card_augArcs_le D cert hmst).choose.toList

theorem mem_outerArcList_iff (x y : AugState D cert hmst)
    (k : AugArcKind (outerPrunedGraph D cert hmst).m) :
    (x, y, k) ∈ outerArcList D cert hmst ↔ AugHasArc D cert hmst x y k := by
  unfold outerArcList
  rw [Finset.mem_toList]
  exact (card_augArcs_le D cert hmst).choose_spec.1 x y k

theorem outerArcList_length_le :
    (outerArcList D cert hmst).length ≤ 8 * G.m + 12 * G.n := by
  unfold outerArcList
  rw [Finset.length_toList]
  exact (card_augArcs_le D cert hmst).choose_spec.2

/-- The augmented outer state graph packaged as a `StateGraph G.toMultigraph`. -/
noncomputable def outerStateGraph : StateGraph G.toMultigraph := by
  classical
  let eqv := outerStateEquiv D cert hmst
  let al := outerArcList D cert hmst
  exact
    { N := Fintype.card (AugState D cert hmst)
      M := al.length
      src := fun i => eqv (al[i]).1
      dst := fun i => eqv (al[i]).2.1
      len := fun i => augArcLen D cert hmst (al[i]).2.2
      len_nonneg := fun i => augArcLen_nonneg D cert hmst _
      proj := fun u => augPhys D cert hmst (eqv.symm u)
      arc_feasible := fun i => by
        have hmem : al[i] ∈ outerArcList D cert hmst := List.getElem_mem i.isLt
        have harc : AugHasArc D cert hmst (al[i]).1 (al[i]).2.1 (al[i]).2.2 :=
          (mem_outerArcList_iff D cert hmst _ _ _).mp hmem
        let hw : AugStateWalk D cert hmst (al[i]).1 (al[i]).2.1 := .cons (al[i]).2.2 harc (.nil _)
        have hdist := G.toMultigraph.dist_le_walk hw.project
        rw [hw.project_len] at hdist
        simp only [Equiv.symm_apply_apply]
        simpa [hw, AugStateWalk.len] using hdist
      outAdj := fun u => (List.finRange al.length).filter fun i => decide (eqv (al[i]).1 = u)
      outAdj_mem := fun u i => by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      outAdj_nodup := fun _ => (List.nodup_finRange _).filter _
      outAdj_sum_len := by
        have hcount : ∀ u : Fin (Fintype.card (AugState D cert hmst)),
            ((List.finRange al.length).filter fun i => decide (eqv (al[i]).1 = u)).length =
            ∑ i : Fin al.length, if eqv (al[i]).1 = u then 1 else 0 := by
          intro u
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          rw [show ((List.finRange _).filter _).toFinset =
            Finset.univ.filter (fun i : Fin al.length => eqv (al[i]).1 = u) by
            ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]]
          rw [Finset.card_filter]
        simp_rw [hcount]; rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_fin al.length }

theorem outerStateGraph_N_le : (outerStateGraph D cert hmst).N ≤ 6 * G.n :=
  card_augState_le D cert hmst

theorem outerStateGraph_M_le : (outerStateGraph D cert hmst).M ≤ 8 * G.m + 12 * G.n :=
  outerArcList_length_le D cert hmst

/-- Native inward outer state of physical vertex `v`. -/
noncomputable def outerNativeIn (v : Fin G.n) : Fin (outerStateGraph D cert hmst).N :=
  outerStateEquiv D cert hmst (.ord ((outerRadialParams D cert hmst).inNativeState v))

@[simp] theorem outerNativeIn_proj (v : Fin G.n) :
    (outerStateGraph D cert hmst).proj (outerNativeIn D cert hmst v) = v := by
  change augPhys D cert hmst ((outerStateEquiv D cert hmst).symm
    (outerStateEquiv D cert hmst (.ord ((outerRadialParams D cert hmst).inNativeState v)))) = v
  rw [Equiv.symm_apply_apply]
  rfl

/-- Convert an `AugStateWalk` to a `StateGraph.Walk` on `outerStateGraph` preserving length and
all-arc threshold bounds. -/
noncomputable def augWalkToStateGraph :
    ∀ {x y : AugState D cert hmst} (w : AugStateWalk D cert hmst x y),
      { q : (outerStateGraph D cert hmst).Walk
              (outerStateEquiv D cert hmst x) (outerStateEquiv D cert hmst y) //
        q.len = w.len ∧
        ∀ (leW : ℝ → Prop), (∀ a, a ≤ w.maxArcLen → leW a) →
          StateWalkAllArcs (fun i => leW ((outerStateGraph D cert hmst).len i)) q }
  | _, _, .nil x =>
      ⟨@StateGraph.Walk.nil _ (outerStateGraph D cert hmst) (outerStateEquiv D cert hmst x),
       rfl, fun _ _ => trivial⟩
  | x, _, .cons (y := y) k harc rest => by
    classical
    obtain ⟨q, hqlen, hqall⟩ := augWalkToStateGraph rest
    have hmem : (x, y, k) ∈ outerArcList D cert hmst :=
      (mem_outerArcList_iff D cert hmst x y k).mpr harc
    let idx : Fin (outerStateGraph D cert hmst).M :=
      ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩
    have heq : (outerArcList D cert hmst)[idx.val]'idx.isLt = (x, y, k) :=
      (List.getElem_of_mem hmem).choose_spec.choose_spec
    have hsrc : (outerStateGraph D cert hmst).src idx = outerStateEquiv D cert hmst x := by
      change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx.val]'idx.isLt).1 = _
      rw [heq]
    have hdst : (outerStateGraph D cert hmst).dst idx = outerStateEquiv D cert hmst y := by
      change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx.val]'idx.isLt).2.1 = _
      rw [heq]
    have hlen : (outerStateGraph D cert hmst).len idx = augArcLen D cert hmst k := by
      change augArcLen D cert hmst ((outerArcList D cert hmst)[idx.val]'idx.isLt).2.2 = _
      rw [heq]
    refine ⟨StateGraph.Walk.cons idx hsrc hdst q, ?_, ?_⟩
    · simp only [StateGraph.Walk.len, AugStateWalk.len, hlen, hqlen]
    · intro leW hle
      refine ⟨by dsimp only; rw [hlen]; exact hle _ (le_max_left _ _), ?_⟩
      exact hqall leW fun a ha => hle a (ha.trans (le_max_right _ _))

/-- Convert a `StateGraph.Walk` on `outerStateGraph` back to an `AugStateWalk`. -/
noncomputable def stateGraphWalkToAug :
    ∀ {a c : Fin (outerStateGraph D cert hmst).N} (q : (outerStateGraph D cert hmst).Walk a c),
      { w : AugStateWalk D cert hmst
              ((outerStateEquiv D cert hmst).symm a) ((outerStateEquiv D cert hmst).symm c) //
        w.len = q.len ∧
        ∀ (leW : ℝ → Prop), leW 0 →
          StateWalkAllArcs (fun i => leW ((outerStateGraph D cert hmst).len i)) q →
          leW w.maxArcLen }
  | _, _, .nil a => ⟨AugStateWalk.nil _, rfl, fun _ h0 _ => h0⟩
  | a, _, @StateGraph.Walk.cons _ _ _ c' _ idx hsrc hdst rest => by
    obtain ⟨w, hwlen, hwall⟩ := stateGraphWalkToAug rest
    let item := (outerArcList D cert hmst)[idx.val]'idx.isLt
    have hmem : item ∈ outerArcList D cert hmst := List.getElem_mem idx.isLt
    have harc0 : AugHasArc D cert hmst item.1 item.2.1 item.2.2 :=
      (mem_outerArcList_iff D cert hmst _ _ _).mp hmem
    have ha_eq : item.1 = (outerStateEquiv D cert hmst).symm a := by
      apply (outerStateEquiv D cert hmst).injective
      exact hsrc.trans ((outerStateEquiv D cert hmst).apply_symm_apply a).symm
    have hc'_eq : item.2.1 = (outerStateEquiv D cert hmst).symm c' := by
      apply (outerStateEquiv D cert hmst).injective
      exact hdst.trans ((outerStateEquiv D cert hmst).apply_symm_apply c').symm
    have harc : AugHasArc D cert hmst
        ((outerStateEquiv D cert hmst).symm a) ((outerStateEquiv D cert hmst).symm c') item.2.2 := by
      rwa [← ha_eq, ← hc'_eq]
    refine ⟨AugStateWalk.cons item.2.2 harc w, ?_, ?_⟩
    · simp only [AugStateWalk.len, StateGraph.Walk.len, hwlen]; rfl
    · intro leW h0 ⟨h1, h2⟩
      have hr := hwall leW h0 h2
      simp only [AugStateWalk.maxArcLen]
      rcases le_total (augArcLen D cert hmst item.2.2) w.maxArcLen with h | h
      · rw [max_eq_right h]; exact hr
      · rw [max_eq_left h]; exact h1


/-- Every physical geodesic in `G` from `s` to `t` lifts to an equal-length walk in
`outerStateGraph` starting at `outerNativeIn s` and ending at a copy of `t`. -/
theorem outerStateGraph_geodesic_lift (s t : Fin G.n) (p : G.toMultigraph.Walk s t)
    (hgeo : ∀ q : G.toMultigraph.Walk s t, p.len ≤ q.len) :
    ∃ u : Fin (outerStateGraph D cert hmst).N,
      (outerStateGraph D cert hmst).proj u = t ∧
      ∃ q : (outerStateGraph D cert hmst).Walk (outerNativeIn D cert hmst s) u,
        q.len = p.len := by
  obtain ⟨z, hz, w, hwlen⟩ := (outer_augmented_geodesic_lift D cert hmst).1 s t p hgeo
  obtain ⟨q, hqlen, _⟩ := augWalkToStateGraph D cert hmst w
  refine ⟨outerStateEquiv D cert hmst z, ?_, q, hqlen.trans hwlen⟩
  change augPhys D cert hmst ((outerStateEquiv D cert hmst).symm (outerStateEquiv D cert hmst z)) = t
  rw [Equiv.symm_apply_apply]; exact hz

end OuterStateGraphPkg

end SSSP.Outer
