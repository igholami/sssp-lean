import SSSP.Auxiliary.WidthCells

/-!
# Auxiliary Atoms at a Width (Section 7.3: Lemma 7.5 / `lem:aux-atom`)

Formalizes Lemma 7.5 (`lem:aux-atom`) of Section 7.3 of the SSSP paper:
- Auxiliary atoms formed by non-root edges with `w'_e < 2 * max q_u q_v`.
- Every atom `Y` has a common graph piece `C`, common width `q`, common `r_Y`, lies inside a
  single pivot-deleted component of `T - A`, has `< b` vertices, and admits a spanning tree of
  defining edges of weight `< 2 q` per edge (`L_Y < 2 q |Y|`, `∑_Y L_Y / q ≤ 2 N`).
-/

set_option autoImplicit false

namespace SSSP.Auxiliary

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

/-! ## Section 4: Lemma 7.5 (`lem:aux-atom`) — Atom Size at an Auxiliary Width -/

section LemmaAtoms

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Auxiliary atom defining edge: non-root edge with `w'_e < 2 * max(q_u, q_v)`. -/
def isAtomEdge (i : Fin (auxGraph D cert).m) : Prop :=
  (auxGraph D cert).u i ≠ auxRoot D cert ∧
  (auxGraph D cert).v i ≠ auxRoot D cert ∧
  (auxGraph D cert).w i <
    2 * max (qVal D cert ((auxGraph D cert).u i)) (qVal D cert ((auxGraph D cert).v i))

noncomputable def atomEdgeSet : Finset (Fin (auxGraph D cert).m) :=
  Finset.univ.filter (fun i => isAtomEdge D cert i)

/-- Auxiliary atom `Y` containing vertex `x`: connected component under `atomEdgeSet`. -/
noncomputable def atomOf (x : Fin (auxGraph D cert).n) : Finset (Fin (auxGraph D cert).n) :=
  Finset.univ.filter fun y =>
    ReachableIn (auxGraph D cert).toMultigraph (atomEdgeSet D cert) x y

theorem self_mem_atomOf (x : Fin (auxGraph D cert).n) : x ∈ atomOf D cert x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ x, reachableIn_refl _ x⟩

theorem atomOf_nonempty (x : Fin (auxGraph D cert).n) : (atomOf D cert x).Nonempty :=
  ⟨x, self_mem_atomOf D cert x⟩

/-- On every atom edge `i ∈ atomEdgeSet`, both endpoints have equal `auxr`, overlapping ranges
(same graph piece), equal `qVal`, and `(auxGraph D cert).w i < 2 * qVal u`. -/
theorem atomEdge_props (hmst : T.IsMST) {i : Fin (auxGraph D cert).m}
    (hi : i ∈ atomEdgeSet D cert) :
    let u := (auxGraph D cert).u i
    let v := (auxGraph D cert).v i
    u ≠ auxRoot D cert ∧ v ≠ auxRoot D cert ∧
    auxr D cert u = auxr D cert v ∧
    i ∈ graphPieceEdgeSet D cert ∧
    graphPieceRep D cert u = graphPieceRep D cert v ∧
    qVal D cert u = qVal D cert v ∧
    (auxGraph D cert).w i < 2 * qVal D cert u := by
  obtain ⟨hu_ne, hv_ne, hlt⟩ := (Finset.mem_filter.mp hi).2
  set u := (auxGraph D cert).u i
  set v := (auxGraph D cert).v i
  have hbt : b_T (auxMST D cert) u v ≤ (auxGraph D cert).w i :=
    mst_bottleneck_le_edge (auxMST_isMST D cert hmst) (Or.inl ⟨rfl, rfl⟩)
  have hqu := (qVal_bounds D cert hu_ne).1
  have hqv := (qVal_bounds D cert hv_ne).1
  have hmax_lt : 2 * max (qVal D cert u) (qVal D cert v) < max (auxr D cert u) (auxr D cert v) := by
    have hpos : 0 < max (auxr D cert u) (auxr D cert v) :=
      lt_of_lt_of_le (auxr_pos_of_ne_root D cert hu_ne) (le_max_left _ _)
    have hle : 2 * max (qVal D cert u) (qVal D cert v) ≤ max (auxr D cert u) (auxr D cert v) / 16 := by
      have : max (qVal D cert u) (qVal D cert v) ≤ max (auxr D cert u) (auxr D cert v) / 32 :=
        max_le (by linarith [le_max_left (auxr D cert u) (auxr D cert v)])
               (by linarith [le_max_right (auxr D cert u) (auxr D cert v)])
      linarith
    linarith
  have heq_r : auxr D cert u = auxr D cert v := by
    by_contra hdiff
    have htu : auxr D cert u ≤ max (b_T (auxMST D cert) u v) (auxr D cert v) :=
      b_T_triangle (auxMST D cert) u v (auxRoot D cert)
    have htv : auxr D cert v ≤ max (b_T (auxMST D cert) v u) (auxr D cert u) :=
      b_T_triangle (auxMST D cert) v u (auxRoot D cert)
    rw [b_T_comm (auxMST D cert) v u] at htv
    rcases lt_or_gt_of_ne hdiff with h1 | h2
    · have hv_le : auxr D cert v ≤ b_T (auxMST D cert) u v := by
        rcases le_total (b_T (auxMST D cert) u v) (auxr D cert u) with h | h
        · rw [max_eq_right h] at htv; linarith
        · rw [max_eq_left h] at htv; exact htv
      have hmax_eq : max (auxr D cert u) (auxr D cert v) = auxr D cert v := max_eq_right (le_of_lt h1)
      linarith
    · have hu_le : auxr D cert u ≤ b_T (auxMST D cert) u v := by
        rcases le_total (b_T (auxMST D cert) u v) (auxr D cert v) with h | h
        · rw [max_eq_right h] at htu; linarith
        · rw [max_eq_left h] at htu; exact htu
      have hmax_eq : max (auxr D cert u) (auxr D cert v) = auxr D cert u := max_eq_left (le_of_lt h2)
      linarith
  have hov : rangesOverlap D cert u v := by
    refine ⟨?_, ?_⟩
    · rw [← heq_r]; linarith [auxr_le_auxR D cert u, auxR_nonneg D cert u]
    · rw [heq_r]; linarith [auxr_le_auxR D cert v, auxR_nonneg D cert v]
  have hi_gp : i ∈ graphPieceEdgeSet D cert :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu_ne, hv_ne, hov⟩
  have hrep : graphPieceRep D cert u = graphPieceRep D cert v :=
    (graphPieceRep_eq_iff D cert u v).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v, reachableIn_of_edge hi_gp (Or.inl ⟨rfl, rfl⟩)⟩)
  have hq_eq : qVal D cert u = qVal D cert v := by
    unfold qVal qIdx; rw [hrep, heq_r]
  refine ⟨hu_ne, hv_ne, heq_r, hi_gp, hrep, hq_eq, ?_⟩
  rw [← hq_eq, max_self] at hlt
  exact hlt

/-- Lifting a walk in `auxMST` that avoids `auxRoot` gives a `T`-walk in `G` avoiding `D.A`. -/
private theorem lift_auxMST_walk_avoiding_root :
    ∀ {x y : Fin (auxGraph D cert).n} (p : (auxGraph D cert).toMultigraph.Walk x y),
      WalkUsesOnly (auxMST D cert).edges p →
      (∀ z ∈ p.support, z ≠ auxRoot D cert) →
      ∃ w : G.toMultigraph.Walk (auxLift D x) (auxLift D y),
        WalkUsesOnly T.edges w ∧ ∀ a ∈ w.support, a ∉ D.A
  | x, _, .nil _, _, hno =>
    ⟨.nil (auxLift D x), trivial, fun a ha => by
      simp only [Multigraph.Walk.support, List.mem_singleton] at ha; subst ha
      exact auxLift_notMem_A D (hno x (List.mem_cons_self))⟩
  | x, z, @Multigraph.Walk.cons _ _ y _ i hstep rest, ⟨hiT, hrestT⟩, hno => by
    have hx_ne : x ≠ auxRoot D cert := hno x List.mem_cons_self
    have hy_ne : y ≠ auxRoot D cert := hno y (List.mem_cons_of_mem _ rest.head_mem_support)
    have hno_r : ∀ z' ∈ rest.support, z' ≠ auxRoot D cert :=
      fun z' hz' => hno z' (List.mem_cons_of_mem _ hz')
    obtain ⟨w_r, hw_rT, hw_rA⟩ := lift_auxMST_walk_avoiding_root rest hrestT hno_r
    set e := auxOrigEdge D cert i
    have heT : e ∈ T.edges := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiT).2).1
    have hstepG : G.toMultigraph.EdgeStep (auxLift D x) (auxLift D y) e := by
      rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hu_notA : G.u e ∉ D.A := fun hA =>
          hx_ne (hu.symm.trans (auxProj_of_mem_A D hA))
        have hv_notA : G.v e ∉ D.A := fun hA =>
          hy_ne (hv.symm.trans (auxProj_of_mem_A D hA))
        have h1 : G.u e = auxLift D x := by rw [← auxLift_auxProj D hu_notA]; exact congrArg (auxLift D) hu
        have h2 : G.v e = auxLift D y := by rw [← auxLift_auxProj D hv_notA]; exact congrArg (auxLift D) hv
        exact Or.inl ⟨h1, h2⟩
      · have hu_notA : G.u e ∉ D.A := fun hA =>
          hy_ne (hu.symm.trans (auxProj_of_mem_A D hA))
        have hv_notA : G.v e ∉ D.A := fun hA =>
          hx_ne (hv.symm.trans (auxProj_of_mem_A D hA))
        have h1 : G.u e = auxLift D y := by rw [← auxLift_auxProj D hu_notA]; exact congrArg (auxLift D) hu
        have h2 : G.v e = auxLift D x := by rw [← auxLift_auxProj D hv_notA]; exact congrArg (auxLift D) hv
        exact Or.inr ⟨h1, h2⟩
    refine ⟨.cons e hstepG w_r, ⟨heT, hw_rT⟩, fun a ha => ?_⟩
    simp only [Multigraph.Walk.support, List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact auxLift_notMem_A D hx_ne
    · exact hw_rA a ha'

/-- Every atom edge connects two vertices in the same pivot-deleted component of `T - A`. -/
theorem atomEdge_samePivotDeletedComp (hmst : T.IsMST) {i : Fin (auxGraph D cert).m}
    (hi : i ∈ atomEdgeSet D cert) :
    SamePivotDeletedComp G T D.A
      (auxLift D ((auxGraph D cert).u i)) (auxLift D ((auxGraph D cert).v i)) := by
  obtain ⟨hu_ne, hv_ne, _, _, _, _, hw_lt⟩ := atomEdge_props D cert hmst hi
  set u := (auxGraph D cert).u i
  set v := (auxGraph D cert).v i
  have hbt_lt : b_T (auxMST D cert) u v < auxr D cert u := by
    have h1 : b_T (auxMST D cert) u v ≤ (auxGraph D cert).w i :=
      mst_bottleneck_le_edge (auxMST_isMST D cert hmst) (Or.inl ⟨rfl, rfl⟩)
    have h2 : 32 * qVal D cert u ≤ auxr D cert u := (qVal_bounds D cert hu_ne).1
    have hq_pos := qVal_pos D cert hu_ne
    linarith
  have hno_root : ∀ z ∈ (treePath (auxMST D cert) u v).support, z ≠ auxRoot D cert := by
    intro z hz hzr
    subst hzr
    have hle := (b_T_le_of_mem_treePath (auxMST D cert) hz).1
    change auxr D cert u ≤ b_T (auxMST D cert) u v at hle
    linarith
  obtain ⟨w, hwT, hwA⟩ := lift_auxMST_walk_avoiding_root D cert
    (treePath (auxMST D cert) u v) (treePath_usesOnly _ _ _) hno_root
  intro z hz
  exact hwA z (treePath_support_subset_of_walk T w hwT hz)

/-- Induced subgraph of `(auxGraph D cert, atomEdgeSet)` on an atom `Y = atomOf x`. -/
noncomputable def atomVertList (x : Fin (auxGraph D cert).n) : List (Fin (auxGraph D cert).n) :=
  (List.finRange (auxGraph D cert).n).filter fun y => decide (y ∈ atomOf D cert x)

theorem atomVertList_nodup (x : Fin (auxGraph D cert).n) : (atomVertList D cert x).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_atomVertList_iff (x y : Fin (auxGraph D cert).n) :
    y ∈ atomVertList D cert x ↔ y ∈ atomOf D cert x := by
  simp [atomVertList]

theorem atomVertList_length (x : Fin (auxGraph D cert).n) :
    (atomVertList D cert x).length = (atomOf D cert x).card := by
  rw [← List.toFinset_card_of_nodup (atomVertList_nodup D cert x)]
  congr 1; ext y; simp [mem_atomVertList_iff]

noncomputable def atomEdgeListOf (x : Fin (auxGraph D cert).n) : List (Fin (auxGraph D cert).m) :=
  (List.finRange (auxGraph D cert).m).filter fun i =>
    decide (i ∈ atomEdgeSet D cert ∧ (auxGraph D cert).u i ∈ atomOf D cert x ∧
      (auxGraph D cert).v i ∈ atomOf D cert x)

theorem mem_atomEdgeListOf_iff (x : Fin (auxGraph D cert).n) (i : Fin (auxGraph D cert).m) :
    i ∈ atomEdgeListOf D cert x ↔
      i ∈ atomEdgeSet D cert ∧ (auxGraph D cert).u i ∈ atomOf D cert x ∧
        (auxGraph D cert).v i ∈ atomOf D cert x := by
  simp [atomEdgeListOf]

/-- Induced `Multigraph` on the atom `atomOf D cert x` using only defining edges from `atomEdgeSet`. -/
noncomputable def atomSubgraph (x : Fin (auxGraph D cert).n) : Multigraph where
  n := (atomVertList D cert x).length
  m := (atomEdgeListOf D cert x).length
  u := fun j =>
    let i := (atomEdgeListOf D cert x)[j.val]'j.isLt
    have hu : (auxGraph D cert).u i ∈ atomVertList D cert x :=
      (mem_atomVertList_iff D cert x _).mpr ((mem_atomEdgeListOf_iff D cert x i).mp (List.getElem_mem j.isLt)).2.1
    ⟨(atomVertList D cert x).idxOf ((auxGraph D cert).u i), List.idxOf_lt_length_iff.mpr hu⟩
  v := fun j =>
    let i := (atomEdgeListOf D cert x)[j.val]'j.isLt
    have hv : (auxGraph D cert).v i ∈ atomVertList D cert x :=
      (mem_atomVertList_iff D cert x _).mpr ((mem_atomEdgeListOf_iff D cert x i).mp (List.getElem_mem j.isLt)).2.2
    ⟨(atomVertList D cert x).idxOf ((auxGraph D cert).v i), List.idxOf_lt_length_iff.mpr hv⟩
  w := fun j => (auxGraph D cert).w ((atomEdgeListOf D cert x)[j.val]'j.isLt)
  w_nonneg := fun j => (auxGraph D cert).w_nonneg _
  adj := fun a =>
    (List.finRange (atomEdgeListOf D cert x).length).filter fun j =>
      decide ((atomVertList D cert x).idxOf ((auxGraph D cert).u ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val ∨
        (atomVertList D cert x).idxOf ((auxGraph D cert).v ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val)
  adj_mem := fun a j => by simp [Fin.ext_iff]
  adj_nodup := fun _ => (List.nodup_finRange _).filter _
  adj_sum_len := by
    have hcount : ∀ a : Fin (atomVertList D cert x).length,
        ((List.finRange (atomEdgeListOf D cert x).length).filter fun j =>
          decide ((atomVertList D cert x).idxOf ((auxGraph D cert).u ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val ∨
            (atomVertList D cert x).idxOf ((auxGraph D cert).v ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val)).length =
        ∑ j : Fin (atomEdgeListOf D cert x).length,
          if (atomVertList D cert x).idxOf ((auxGraph D cert).u ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val ∨
            (atomVertList D cert x).idxOf ((auxGraph D cert).v ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val
          then 1 else 0 := by
      intro a
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      have heq : ((List.finRange (atomEdgeListOf D cert x).length).filter fun j =>
          decide ((atomVertList D cert x).idxOf ((auxGraph D cert).u ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val ∨
            (atomVertList D cert x).idxOf ((auxGraph D cert).v ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val)).toFinset =
        Finset.univ.filter (fun j : Fin (atomEdgeListOf D cert x).length =>
          (atomVertList D cert x).idxOf ((auxGraph D cert).u ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val ∨
            (atomVertList D cert x).idxOf ((auxGraph D cert).v ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val) := by
        ext j; simp
      rw [heq, Finset.card_filter]
    simp_rw [hcount]
    rw [Finset.sum_comm]
    calc ∑ j : Fin (atomEdgeListOf D cert x).length, ∑ a : Fin (atomVertList D cert x).length,
            (if (atomVertList D cert x).idxOf ((auxGraph D cert).u ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val ∨
              (atomVertList D cert x).idxOf ((auxGraph D cert).v ((atomEdgeListOf D cert x)[j.val]'j.isLt)) = a.val
            then 1 else 0)
        ≤ ∑ _j : Fin (atomEdgeListOf D cert x).length, 2 := by
          apply Finset.sum_le_sum; intro j _
          let i := (atomEdgeListOf D cert x)[j.val]'j.isLt
          have hu : (auxGraph D cert).u i ∈ atomVertList D cert x :=
            (mem_atomVertList_iff D cert x _).mpr ((mem_atomEdgeListOf_iff D cert x i).mp (List.getElem_mem j.isLt)).2.1
          have hv : (auxGraph D cert).v i ∈ atomVertList D cert x :=
            (mem_atomVertList_iff D cert x _).mpr ((mem_atomEdgeListOf_iff D cert x i).mp (List.getElem_mem j.isLt)).2.2
          let au : Fin (atomVertList D cert x).length := ⟨(atomVertList D cert x).idxOf ((auxGraph D cert).u i), List.idxOf_lt_length_iff.mpr hu⟩
          let av : Fin (atomVertList D cert x).length := ⟨(atomVertList D cert x).idxOf ((auxGraph D cert).v i), List.idxOf_lt_length_iff.mpr hv⟩
          calc ∑ a : Fin (atomVertList D cert x).length,
                (if au.val = a.val ∨ av.val = a.val then 1 else 0)
              ≤ ∑ a : Fin (atomVertList D cert x).length,
                  ((if au = a then 1 else 0) + (if av = a then 1 else 0)) := by
                apply Finset.sum_le_sum; intro a _
                by_cases h1 : au = a <;> by_cases h2 : av = a
                · simp [h1, h2]
                · simp [h1, h2]
                · simp [h1, h2]
                · have h1' : au.val ≠ a.val := fun h => h1 (Fin.ext h)
                  have h2' : av.val ≠ a.val := fun h => h2 (Fin.ext h)
                  simp [h1, h2, h1', h2']
            _ = 2 := by rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq, Finset.mem_univ]
      _ = 2 * (atomEdgeListOf D cert x).length := by simp [mul_comm]

theorem atomSubgraph_connected (x : Fin (auxGraph D cert).n) :
    ∀ a b : Fin (atomSubgraph D cert x).n, (atomSubgraph D cert x).Reachable a b := by
  intro a b
  set va := (atomVertList D cert x)[a.val]'a.isLt
  set vb := (atomVertList D cert x)[b.val]'b.isLt
  have hva : va ∈ atomOf D cert x := (mem_atomVertList_iff D cert x _).mp (List.getElem_mem a.isLt)
  have hvb : vb ∈ atomOf D cert x := (mem_atomVertList_iff D cert x _).mp (List.getElem_mem b.isLt)
  obtain ⟨p, hp⟩ := reachableIn_trans (reachableIn_symm (Finset.mem_filter.mp hva).2)
    (Finset.mem_filter.mp hvb).2
  have hlift : ∀ {u v : Fin (auxGraph D cert).n} (q : (auxGraph D cert).toMultigraph.Walk u v),
      WalkUsesOnly (atomEdgeSet D cert) q →
      (hu : u ∈ atomOf D cert x) → (hv : v ∈ atomOf D cert x) →
      (atomSubgraph D cert x).Reachable
        ⟨(atomVertList D cert x).idxOf u, List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert x u).mpr hu)⟩
        ⟨(atomVertList D cert x).idxOf v, List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert x v).mpr hv)⟩ := by
    intro u v q hq hu hv
    induction q with
    | nil _ => exact (atomSubgraph D cert x).reachable_refl _
    | @cons x₀ y₀ z₀ i hstep rest ih =>
      have hy : y₀ ∈ atomOf D cert x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y₀,
          reachableIn_trans (Finset.mem_filter.mp hu).2 (reachableIn_of_edge hq.1 hstep)⟩
      have hi_mem : i ∈ atomEdgeListOf D cert x := by
        rw [mem_atomEdgeListOf_iff]
        refine ⟨hq.1, ?_, ?_⟩
        · rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact hu
          · rw [h1]; exact hy
        · rcases hstep with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]; exact hy
          · rw [h2]; exact hu
      let j : Fin (atomSubgraph D cert x).m :=
        ⟨(atomEdgeListOf D cert x).idxOf i, List.idxOf_lt_length_iff.mpr hi_mem⟩
      have hjeq : (atomEdgeListOf D cert x)[j.val]'j.isLt = i := List.getElem_idxOf _
      have hstep' : (atomSubgraph D cert x).EdgeStep
          ⟨(atomVertList D cert x).idxOf x₀, List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert x x₀).mpr hu)⟩
          ⟨(atomVertList D cert x).idxOf y₀, List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert x y₀).mpr hy)⟩ j := by
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          constructor
          · ext
            change (atomVertList D cert x).idxOf ((auxGraph D cert).u ((atomEdgeListOf D cert x)[j.val]'j.isLt)) =
              (atomVertList D cert x).idxOf x₀
            rw [hjeq, h1]
          · ext
            change (atomVertList D cert x).idxOf ((auxGraph D cert).v ((atomEdgeListOf D cert x)[j.val]'j.isLt)) =
              (atomVertList D cert x).idxOf y₀
            rw [hjeq, h2]
        · right
          constructor
          · ext
            change (atomVertList D cert x).idxOf ((auxGraph D cert).u ((atomEdgeListOf D cert x)[j.val]'j.isLt)) =
              (atomVertList D cert x).idxOf y₀
            rw [hjeq, h1]
          · ext
            change (atomVertList D cert x).idxOf ((auxGraph D cert).v ((atomEdgeListOf D cert x)[j.val]'j.isLt)) =
              (atomVertList D cert x).idxOf x₀
            rw [hjeq, h2]
      exact (atomSubgraph D cert x).reachable_trans ⟨.cons j hstep' (.nil _)⟩ (ih hq.2 hy hv)
  have hr := hlift p hp hva hvb
  have ha_eq : (⟨(atomVertList D cert x).idxOf va,
      List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert x va).mpr hva)⟩ :
      Fin (atomSubgraph D cert x).n) = a := by
    ext; exact List.Nodup.idxOf_getElem (atomVertList_nodup D cert x) a.val a.isLt
  have hb_eq : (⟨(atomVertList D cert x).idxOf vb,
      List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert x vb).mpr hvb)⟩ :
      Fin (atomSubgraph D cert x).n) = b := by
    ext; exact List.Nodup.idxOf_getElem (atomVertList_nodup D cert x) b.val b.isLt
  rwa [ha_eq, hb_eq] at hr

/-- Compute the canonical defining-edge spanning tree used by an atom.
The minimum-spanning-tree routine returns its actual selected edge set. -/
noncomputable def buildAtomSpanningTree (x : Fin (auxGraph D cert).n) :
    Comp (SpanningTree (atomSubgraph D cert x)) :=
  buildMST (atomSubgraph D cert x) (atomSubgraph_connected D cert x)
    (by change 1 ≤ (atomVertList D cert x).length
        rw [atomVertList_length]; exact Finset.card_pos.mpr (atomOf_nonempty D cert x))

/-- Canonical defining-edge tree, identified with the computed tree above. -/
noncomputable def atomSpanningTree (x : Fin (auxGraph D cert).n) :
    SpanningTree (atomSubgraph D cert x) :=
  (buildAtomSpanningTree D cert x).val

@[simp] theorem buildAtomSpanningTree_val (x : Fin (auxGraph D cert).n) :
    (buildAtomSpanningTree D cert x).val = atomSpanningTree D cert x := rfl

theorem buildAtomSpanningTree_cost (x : Fin (auxGraph D cert).n) :
    ((buildAtomSpanningTree D cert x).cost : ℝ) ≤
      2000 * (((atomSubgraph D cert x).m : ℝ) +
        ((atomSubgraph D cert x).n : ℝ) * tau (atomSubgraph D cert x).n) :=
  buildMST_cost _ _ _

attribute [irreducible] atomSpanningTree

/-- Total weight `L_Y` of the spanning tree of defining edges of atom `Y = atomOf x`. -/
noncomputable def atomTreeWeight (x : Fin (auxGraph D cert).n) : ℝ :=
  (atomSpanningTree D cert x).totalWeight

/-- **Lemma 7.5 (`lem:aux-atom`)**: Every auxiliary atom `Y = atomOf x` (`x ≠ rootA`) has:
1. Common graph piece `C`, common bottleneck `r_Y`, and common width `q_Y`.
2. Lies inside one pivot-deleted component of `T - A` and has `< b` vertices.
3. Admits a spanning tree `atomSpanningTree x` of defining edges, each of weight `< 2 * q_Y`,
   with total weight `L_Y < 2 * q_Y * |Y|`. -/
theorem atom_properties (hmst : T.IsMST) {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert) :
    (∀ y ∈ atomOf D cert x,
      y ≠ auxRoot D cert ∧
      graphPieceRep D cert y = graphPieceRep D cert x ∧
      auxr D cert y = auxr D cert x ∧
      qVal D cert y = qVal D cert x ∧
      auxLift D y ∈ pivotDeletedComp G T D.A (auxLift D x)) ∧
    (atomOf D cert x).card < b ∧
    (∀ j ∈ (atomSpanningTree D cert x).edges,
      (atomSubgraph D cert x).w j < 2 * qVal D cert x) ∧
    atomTreeWeight D cert x < 2 * qVal D cert x * ((atomOf D cert x).card : ℝ) := by
  have hmem_props : ∀ y ∈ atomOf D cert x,
      y ≠ auxRoot D cert ∧
      graphPieceRep D cert y = graphPieceRep D cert x ∧
      auxr D cert y = auxr D cert x ∧
      qVal D cert y = qVal D cert x ∧
      auxLift D y ∈ pivotDeletedComp G T D.A (auxLift D x) := by
    intro y hy
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hy).2
    have hwalk : ∀ {a c : Fin (auxGraph D cert).n} (q : (auxGraph D cert).toMultigraph.Walk a c),
        WalkUsesOnly (atomEdgeSet D cert) q → a ≠ auxRoot D cert →
        c ≠ auxRoot D cert ∧
        graphPieceRep D cert c = graphPieceRep D cert a ∧
        auxr D cert c = auxr D cert a ∧
        qVal D cert c = qVal D cert a ∧
        SamePivotDeletedComp G T D.A (auxLift D a) (auxLift D c) := by
      intro a c q hq ha
      induction q with
      | nil z =>
        refine ⟨ha, rfl, rfl, rfl, fun w hw => ?_⟩
        rw [treePath_self] at hw; simp only [Multigraph.Walk.support, List.mem_singleton] at hw
        subst hw; exact auxLift_notMem_A D ha
      | @cons x₀ y₀ z₀ i hstep rest ih =>
        obtain ⟨hu_ne, hv_ne, heq_r, _, hrep, hq_eq, _⟩ := atomEdge_props D cert hmst hq.1
        have hspd := atomEdge_samePivotDeletedComp D cert hmst hq.1
        have hstep_props : y₀ ≠ auxRoot D cert ∧
            graphPieceRep D cert y₀ = graphPieceRep D cert x₀ ∧
            auxr D cert y₀ = auxr D cert x₀ ∧
            qVal D cert y₀ = qVal D cert x₀ ∧
            SamePivotDeletedComp G T D.A (auxLift D x₀) (auxLift D y₀) := by
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hv_ne, hrep.symm, heq_r.symm, hq_eq.symm, hspd⟩
          · exact ⟨hu_ne, hrep, heq_r, hq_eq, samePivotDeletedComp_symm G T hspd⟩
        obtain ⟨hz_ne, hz_rep, hz_r, hz_q, hz_spd⟩ := ih hq.2 hstep_props.1
        exact ⟨hz_ne, hz_rep.trans hstep_props.2.1, hz_r.trans hstep_props.2.2.1,
          hz_q.trans hstep_props.2.2.2.1,
          samePivotDeletedComp_trans G T hstep_props.2.2.2.2 hz_spd⟩
    obtain ⟨hy_ne, hy_rep, hy_r, hy_q, hy_spd⟩ := hwalk p hp hx
    exact ⟨hy_ne, hy_rep, hy_r, hy_q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_spd⟩⟩
  have hcard_lt : (atomOf D cert x).card < b := by
    have hinj : Set.InjOn (fun y : Fin (auxGraph D cert).n => auxLift D y)
        (atomOf D cert x : Set (Fin (auxGraph D cert).n)) := fun a ha b' hb' heq =>
      auxLift_inj_nonRoot D (hmem_props a ha).1 (hmem_props b' hb').1 heq
    have hsub : (atomOf D cert x).image (fun y => auxLift D y) ⊆
        pivotDeletedComp G T D.A (auxLift D x) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (hmem_props y hy).2.2.2.2
    calc (atomOf D cert x).card
        = ((atomOf D cert x).image (fun y => auxLift D y)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (pivotDeletedComp G T D.A (auxLift D x)).card := Finset.card_le_card hsub
      _ < b := D.comp_card_lt (auxLift D x) (auxLift_notMem_A D hx)
  have hedge_lt : ∀ j ∈ (atomSpanningTree D cert x).edges,
      (atomSubgraph D cert x).w j < 2 * qVal D cert x := by
    intro j _
    set i := (atomEdgeListOf D cert x)[j.val]'j.isLt
    have hi_spec := (mem_atomEdgeListOf_iff D cert x i).mp (List.getElem_mem j.isLt)
    have hlt_u := (atomEdge_props D cert hmst hi_spec.1).2.2.2.2.2.2
    have hqu := (hmem_props _ hi_spec.2.1).2.2.2.1
    change (auxGraph D cert).w i < 2 * qVal D cert x
    linarith
  have hweight_lt : atomTreeWeight D cert x < 2 * qVal D cert x * ((atomOf D cert x).card : ℝ) := by
    unfold atomTreeWeight SpanningTree.totalWeight
    have hcard_edges : (atomSpanningTree D cert x).edges.card + 1 = (atomOf D cert x).card := by
      have h1 := (atomSpanningTree D cert x).card_edges (by
        change 1 ≤ (atomVertList D cert x).length
        rw [atomVertList_length]; exact Finset.card_pos.mpr (atomOf_nonempty D cert x))
      change (atomSpanningTree D cert x).edges.card + 1 = (atomVertList D cert x).length at h1
      rwa [atomVertList_length] at h1
    have hsum_le : (∑ j ∈ (atomSpanningTree D cert x).edges, (atomSubgraph D cert x).w j) ≤
        ((atomSpanningTree D cert x).edges.card : ℝ) * (2 * qVal D cert x) := by
      calc (∑ j ∈ (atomSpanningTree D cert x).edges, (atomSubgraph D cert x).w j)
          ≤ ∑ _j ∈ (atomSpanningTree D cert x).edges, (2 * qVal D cert x) :=
            Finset.sum_le_sum fun j hj => le_of_lt (hedge_lt j hj)
        _ = ((atomSpanningTree D cert x).edges.card : ℝ) * (2 * qVal D cert x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hq_pos := qVal_pos D cert hx
    have hcardR : ((atomSpanningTree D cert x).edges.card : ℝ) + 1 = ((atomOf D cert x).card : ℝ) := by
      exact_mod_cast hcard_edges
    nlinarith
  exact ⟨hmem_props, hcard_lt, hedge_lt, hweight_lt⟩

/-- Canonical representative of atom `atomOf x` (minimum `.val` vertex). -/
noncomputable def atomRep (x : Fin (auxGraph D cert).n) : Fin (auxGraph D cert).n :=
  ((atomOf D cert x).exists_min_image (fun z => z.val) (atomOf_nonempty D cert x)).choose

noncomputable def atomReps : Finset (Fin (auxGraph D cert).n) :=
  (nonRootVerts D cert).image (atomRep D cert)

/-- **Sum of normalized atom tree weights**: `∑_Y L_Y / q_Y ≤ 2 * N`. -/
theorem sum_atom_tree_weight_div_q_le (hmst : T.IsMST) :
    (∑ r ∈ atomReps D cert, atomTreeWeight D cert r / qVal D cert r) ≤ 2 * (G.n : ℝ) := by
  have hatom_eq : ∀ {x y : Fin (auxGraph D cert).n}, y ∈ atomOf D cert x →
      atomOf D cert y = atomOf D cert x := by
    intro x y hy
    have hxy := (Finset.mem_filter.mp hy).2
    ext z; simp only [atomOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hyz => reachableIn_trans hxy hyz, fun hxz => reachableIn_trans (reachableIn_symm hxy) hxz⟩
  have hrep_mem : ∀ x, atomRep D cert x ∈ atomOf D cert x := fun x =>
    ((atomOf D cert x).exists_min_image (fun z => z.val) (atomOf_nonempty D cert x)).choose_spec.1
  have hrep_min : ∀ x y, y ∈ atomOf D cert x → (atomRep D cert x).val ≤ y.val := fun x =>
    ((atomOf D cert x).exists_min_image (fun z => z.val) (atomOf_nonempty D cert x)).choose_spec.2
  have hrep_eq : ∀ {x y}, y ∈ atomOf D cert x → atomRep D cert y = atomRep D cert x := by
    intro x y hy
    have heq := hatom_eq hy
    exact Fin.ext (le_antisymm (hrep_min y _ (heq.symm ▸ hrep_mem x)) (hrep_min x _ (heq ▸ hrep_mem y)))
  have hrep_idemp : ∀ x, atomRep D cert (atomRep D cert x) = atomRep D cert x :=
    fun x => hrep_eq (hrep_mem x)
  have hdisj : Set.PairwiseDisjoint (atomReps D cert : Set (Fin (auxGraph D cert).n))
      (atomOf D cert) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hr₂
    have h1 := hrep_eq hz₁; have h2 := hrep_eq hz₂
    rw [hrep_idemp] at h1 h2
    exact hne (h1.symm.trans h2)
  have hr_ne : ∀ r ∈ atomReps D cert, r ≠ auxRoot D cert := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact ((atom_properties D cert hmst ((mem_nonRootVerts_iff D cert x).mp hx)).1
      _ (hrep_mem x)).1
  have hsub : (atomReps D cert).biUnion (atomOf D cert) ⊆ nonRootVerts D cert := by
    intro z hz
    obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
    exact (mem_nonRootVerts_iff D cert z).mpr
      ((atom_properties D cert hmst (hr_ne r hr)).1 z hzr).1
  calc (∑ r ∈ atomReps D cert, atomTreeWeight D cert r / qVal D cert r)
      ≤ ∑ r ∈ atomReps D cert, 2 * ((atomOf D cert r).card : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hlt := (atom_properties D cert hmst (hr_ne r hr)).2.2.2
        have hq := qVal_pos D cert (hr_ne r hr)
        exact le_of_lt ((div_lt_iff₀ hq).mpr (by linarith))
    _ = 2 * ((∑ r ∈ atomReps D cert, (atomOf D cert r).card : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Nat.cast_sum]
    _ = 2 * (((atomReps D cert).biUnion (atomOf D cert)).card : ℝ) := by
        rw [Finset.card_biUnion hdisj]
    _ ≤ 2 * (G.n : ℝ) := by
        have hle : ((atomReps D cert).biUnion (atomOf D cert)).card ≤ G.n :=
          (Finset.card_le_card hsub).trans (nonRootVerts_card_le D cert)
        have hleR : (((atomReps D cert).biUnion (atomOf D cert)).card : ℝ) ≤ (G.n : ℝ) := by
          exact_mod_cast hle
        linarith

end LemmaAtoms

end SSSP.Auxiliary
