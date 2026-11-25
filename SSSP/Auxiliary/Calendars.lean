import SSSP.Auxiliary.AuxAtoms

/-!
# Marker DAG and Constructive `buildCalendars` (Section 7.3: Lemma 7.6 / `lem:calendar`)

Formalizes Lemma 7.6 (`lem:calendar`) of Section 7.3 of the SSSP paper, building on
`OctaveSpans` (Lemma 7.3), `WidthCells` (Lemma 7.4), and `AuxAtoms` (Lemma 7.5):
- Interpiece marker arcs `U_u^+ → 16 q_v` for edges crossing graph pieces with `r_v > 16 R_u`,
  proving `U_u^+ ≤ 2 R_u < r_v / 8 < r_v / 4 < 16 q_v`.
- Combined marker `Digraph` `markerDAG` of size `O(m + N)` certified acyclic (`IsDAG`).
- Constructive `buildCalendars : Comp (AuxiliaryCalendarData ...)` with total cost
  `O(m + N * (1 + log log(b + 4)))` operations.
-/

set_option autoImplicit false

namespace SSSP.Auxiliary

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

/-! ## Section 5: Lemma 7.6 (`lem:calendar`) — Marker DAG and Constructive `buildCalendars` -/

section MarkerDAGAndBuild

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- **Interpiece Time Separation (Lemma 7.6)**:
For non-root vertices `u, v` with `r_v > 16 R_u`:
1. `J_u ≤ R_u < r_v ≤ J_v` (only `u` can precede `v` on an auxiliary geodesic).
2. `U_u^+ ≤ 2 R_u < r_v / 8 < r_v / 4 < 16 q_v`, so the marker arc `U_u^+ → 16 q_v`
   strictly advances numerical time! -/
theorem interpiece_J_and_marker_lt (hmst : T.IsMST) {u v : Fin (auxGraph D cert).n}
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hgap : 16 * auxR D cert u < auxr D cert v) :
    (J_aux D cert u ≤ auxR D cert u ∧ auxR D cert u < auxr D cert v ∧
      auxr D cert v ≤ J_aux D cert v) ∧
    (uVal D cert u ≤ 2 * auxR D cert u ∧
      2 * auxR D cert u < auxr D cert v / 8 ∧
      auxr D cert v / 8 < auxr D cert v / 4 ∧
      auxr D cert v / 4 < 16 * qVal D cert v) ∧
    uVal D cert u < 16 * qVal D cert v := by
  have hJu := J_aux_sandwich D cert hmst u
  have hJv := J_aux_sandwich D cert hmst v
  have hRu_pos := auxR_pos_of_ne_root D cert hu
  have hrv_pos := auxr_pos_of_ne_root D cert hv
  have hUu := (uVal_bounds D cert hu).2.1
  have hqv := (qVal_bounds D cert hv).2
  refine ⟨⟨hJu.2.1, by linarith, hJv.1⟩, ⟨hUu, by linarith, by linarith, by linarith⟩, by linarith⟩

/-- Every auxiliary edge between non-root vertices in distinct graph pieces has a unique
strictly-increasing orientation (`16 R_u < r_v`). -/
theorem interpiece_edge_orient {i : Fin (auxGraph D cert).m}
    (hu : (auxGraph D cert).u i ≠ auxRoot D cert)
    (hv : (auxGraph D cert).v i ≠ auxRoot D cert)
    (hdiff : graphPieceRep D cert ((auxGraph D cert).u i) ≠
      graphPieceRep D cert ((auxGraph D cert).v i)) :
    (16 * auxR D cert ((auxGraph D cert).u i) < auxr D cert ((auxGraph D cert).v i)) ∨
    (16 * auxR D cert ((auxGraph D cert).v i) < auxr D cert ((auxGraph D cert).u i)) := by
  by_contra hnot
  push Not at hnot
  have hov : rangesOverlap D cert ((auxGraph D cert).u i) ((auxGraph D cert).v i) := ⟨hnot.1, hnot.2⟩
  have hi_gp : i ∈ graphPieceEdgeSet D cert :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu, hv, hov⟩
  have hrep : graphPieceRep D cert ((auxGraph D cert).u i) =
      graphPieceRep D cert ((auxGraph D cert).v i) :=
    (graphPieceRep_eq_iff D cert _ _).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, reachableIn_of_edge hi_gp (Or.inl ⟨rfl, rfl⟩)⟩)
  exact hdiff hrep

/-- Sorted integer marker chain `(pieceMarkerCoords c).sort (· ≤ ·)` for graph piece `c`. -/
noncomputable def pieceChain (c : Fin (auxGraph D cert).n) : List ℕ :=
  (pieceMarkerCoords D cert c).sort (· ≤ ·)

theorem pieceChain_strictMono (c : Fin (auxGraph D cert).n) :
    (pieceChain D cert c).Pairwise (· < ·) := by
  have hs := Finset.pairwise_sort (pieceMarkerCoords D cert c) (· ≤ ·)
  have hnd := Finset.sort_nodup (pieceMarkerCoords D cert c) (· ≤ ·)
  have hmerge : ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Pairwise (· ≠ ·) → l.Pairwise (· < ·) := by
    intro l h1 h2
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a t ih =>
      obtain ⟨ha1, ht1⟩ := List.pairwise_cons.mp h1
      obtain ⟨ha2, ht2⟩ := List.pairwise_cons.mp h2
      exact List.pairwise_cons.mpr ⟨fun b hb => lt_of_le_of_ne (ha1 b hb) (ha2 b hb), ih ht1 ht2⟩
  exact hmerge hs hnd

/-- Duplicate-free list of all marker vertices `(c, m)` across all graph pieces `c ∈ graphPieceReps`. -/
noncomputable def allMarkersList : List (Fin (auxGraph D cert).n × ℕ) :=
  ((List.finRange (auxGraph D cert).n).filter fun c => decide (c ∈ graphPieceReps D cert)).flatMap
    fun c => (pieceChain D cert c).map fun m => (c, m)

theorem allMarkersList_nodup : (allMarkersList D cert).Nodup := by
  unfold allMarkersList
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => (Finset.sort_nodup (pieceMarkerCoords D cert c) (· ≤ ·)).map
    (fun _ _ h => by cases h; rfl), ?_⟩
  have hnd_c := (List.nodup_finRange (auxGraph D cert).n).filter (fun c => decide (c ∈ graphPieceReps D cert))
  refine hnd_c.imp_of_mem fun {c₁ c₂} _ _ hne => ?_
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
  cases heq; exact hne rfl

theorem mem_allMarkersList_iff (c : Fin (auxGraph D cert).n) (m : ℕ) :
    (c, m) ∈ allMarkersList D cert ↔
      c ∈ graphPieceReps D cert ∧ m ∈ pieceMarkerCoords D cert c := by
  simp only [allMarkersList, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_map, Prod.mk.injEq, pieceChain, Finset.mem_sort]
  constructor
  · rintro ⟨c', hc', m', hm', rfl, rfl⟩; exact ⟨hc', hm'⟩
  · rintro ⟨hc, hm⟩; exact ⟨c, hc, m, hm, rfl, rfl⟩

theorem allMarkersList_length_le : (allMarkersList D cert).length ≤ 1056 * G.n := by
  have hlen : (allMarkersList D cert).length =
      ∑ c ∈ graphPieceReps D cert, (pieceMarkerCoords D cert c).card := by
    rw [← List.toFinset_card_of_nodup (allMarkersList_nodup D cert)]
    have hbi : (allMarkersList D cert).toFinset =
        (graphPieceReps D cert).biUnion fun c =>
          (pieceMarkerCoords D cert c).image fun m => (c, m) := by
      ext ⟨c, m⟩
      simp [mem_allMarkersList_iff]
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ =>
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      cases heq; exact hne rfl
  rw [hlen]
  exact total_markers_le D cert

/-- Numerical physical time of marker `idx : Fin (allMarkersList D cert).length`. -/
noncomputable def markerTime (idx : Fin (allMarkersList D cert).length) : ℝ :=
  let p := (allMarkersList D cert)[idx.val]'idx.isLt
  (p.2 : ℝ) * gridOrigin D cert p.1

/-- Index of `(c, m)` in `allMarkersList` (when valid). -/
noncomputable def markerIdx (c : Fin (auxGraph D cert).n) (m : ℕ)
    (h : c ∈ graphPieceReps D cert ∧ m ∈ pieceMarkerCoords D cert c) :
    Fin (allMarkersList D cert).length :=
  ⟨(allMarkersList D cert).idxOf (c, m),
    List.idxOf_lt_length_iff.mpr ((mem_allMarkersList_iff D cert c m).mpr h)⟩

theorem markerTime_markerIdx (c : Fin (auxGraph D cert).n) (m : ℕ)
    (h : c ∈ graphPieceReps D cert ∧ m ∈ pieceMarkerCoords D cert c) :
    markerTime D cert (markerIdx D cert c m h) = (m : ℝ) * gridOrigin D cert c := by
  unfold markerTime markerIdx
  have hget : (allMarkersList D cert)[(allMarkersList D cert).idxOf (c, m)]'(List.idxOf_lt_length_iff.mpr
      ((mem_allMarkersList_iff D cert c m).mpr h)) = (c, m) := List.getElem_idxOf _
  rw [hget]

/-- Consecutive-chain successor of marker `idx` inside its graph piece (if not the last marker). -/
noncomputable def chainNextOpt (idx : Fin (allMarkersList D cert).length) :
    Option (Fin (allMarkersList D cert).length) :=
  let p := (allMarkersList D cert)[idx.val]'idx.isLt
  let ch := pieceChain D cert p.1
  let pos := ch.idxOf p.2
  if hlt : pos + 1 < ch.length then
    let m' := ch[pos + 1]'hlt
    have hp_mem : (p.1, p.2) ∈ allMarkersList D cert := List.getElem_mem idx.isLt
    have hc : p.1 ∈ graphPieceReps D cert := ((mem_allMarkersList_iff D cert p.1 p.2).mp hp_mem).1
    have hm' : m' ∈ pieceMarkerCoords D cert p.1 :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
    some (markerIdx D cert p.1 m' ⟨hc, hm'⟩)
  else none

theorem chainNextOpt_time_lt (idx next : Fin (allMarkersList D cert).length)
    (h : chainNextOpt D cert idx = some next) :
    markerTime D cert idx < markerTime D cert next := by
  unfold chainNextOpt at h
  dsimp only at h
  split_ifs at h with hlt
  · cases h
    set p := (allMarkersList D cert)[idx.val]'idx.isLt
    set ch := pieceChain D cert p.1
    have hp_mem : (p.1, p.2) ∈ allMarkersList D cert := List.getElem_mem idx.isLt
    have ⟨hc, hm⟩ := (mem_allMarkersList_iff D cert p.1 p.2).mp hp_mem
    have hc_ne := (mem_nonRootVerts_iff D cert p.1).mp (graphPieceReps_subset_nonRoot D cert hc)
    have hpos_lt : ch.idxOf p.2 < ch.length :=
      List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hm)
    have hlt_nat : p.2 < ch[ch.idxOf p.2 + 1]'hlt := by
      have hpw := List.pairwise_iff_getElem.mp (pieceChain_strictMono D cert p.1)
        (ch.idxOf p.2) (ch.idxOf p.2 + 1) hpos_lt hlt (by omega)
      rwa [List.getElem_idxOf hpos_lt] at hpw
    rw [markerTime_markerIdx]
    change (p.2 : ℝ) * gridOrigin D cert p.1 <
      ((ch[ch.idxOf p.2 + 1]'hlt : ℕ) : ℝ) * gridOrigin D cert p.1
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt_nat) (gridOrigin_pos D cert hc_ne)

/-- Oriented interpiece marker arc `(src, dst)` produced by an auxiliary edge `i`, if `i`
crosses between two distinct graph pieces. -/
noncomputable def interpieceArcOpt (i : Fin (auxGraph D cert).m) :
    Option (Fin (allMarkersList D cert).length × Fin (allMarkersList D cert).length) :=
  let u := (auxGraph D cert).u i
  let v := (auxGraph D cert).v i
  if hne : u ≠ auxRoot D cert ∧ v ≠ auxRoot D cert ∧
      graphPieceRep D cert u ≠ graphPieceRep D cert v then
    if 16 * auxR D cert u < auxr D cert v then
      let cu := graphPieceRep D cert u
      let cv := graphPieceRep D cert v
      have hcu : cu ∈ graphPieceReps D cert :=
        Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert u).mpr hne.1)
      have hcv : cv ∈ graphPieceReps D cert :=
        Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert v).mpr hne.2.1)
      some (markerIdx D cert cu (2 ^ uIdx D cert u) ⟨hcu, uIdx_pow_mem_pieceMarkerCoords D cert hne.1⟩,
            markerIdx D cert cv (16 * 2 ^ qIdx D cert v) ⟨hcv, sixteen_qIdx_mem_pieceMarkerCoords D cert hne.2.1⟩)
    else
      let cv := graphPieceRep D cert v
      let cu := graphPieceRep D cert u
      have hcv : cv ∈ graphPieceReps D cert :=
        Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert v).mpr hne.2.1)
      have hcu : cu ∈ graphPieceReps D cert :=
        Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert u).mpr hne.1)
      some (markerIdx D cert cv (2 ^ uIdx D cert v) ⟨hcv, uIdx_pow_mem_pieceMarkerCoords D cert hne.2.1⟩,
            markerIdx D cert cu (16 * 2 ^ qIdx D cert u) ⟨hcu, sixteen_qIdx_mem_pieceMarkerCoords D cert hne.1⟩)
  else none

theorem interpieceArcOpt_time_lt (hmst : T.IsMST) (i : Fin (auxGraph D cert).m)
    (src dst : Fin (allMarkersList D cert).length)
    (h : interpieceArcOpt D cert i = some (src, dst)) :
    markerTime D cert src < markerTime D cert dst := by
  unfold interpieceArcOpt at h
  dsimp only at h
  split_ifs at h with hne hdir
  · cases h
    rw [markerTime_markerIdx, markerTime_markerIdx]
    have hlt := (interpiece_J_and_marker_lt D cert hmst hne.1 hne.2.1 hdir).2.2
    unfold uVal qVal gridVal at hlt
    push_cast; linarith
  · cases h
    rw [markerTime_markerIdx, markerTime_markerIdx]
    have hor := interpiece_edge_orient D cert hne.1 hne.2.1 hne.2.2
    have hrev : 16 * auxR D cert ((auxGraph D cert).v i) < auxr D cert ((auxGraph D cert).u i) :=
      hor.resolve_left hdir
    have hlt := (interpiece_J_and_marker_lt D cert hmst hne.2.1 hne.1 hrev).2.2
    unfold uVal qVal gridVal at hlt
    push_cast; linarith

/-- Combined marker DAG (Lemma 7.6): vertices are all merged markers across all graph pieces;
arcs are consecutive chain arcs plus oriented interpiece marker arcs `U_u^+ → 16 q_v`. -/
noncomputable def markerDAG : Digraph where
  k := (allMarkersList D cert).length
  l := (allMarkersList D cert).length + (auxGraph D cert).m
  adj := fun a =>
    (match chainNextOpt D cert a with | none => [] | some b => [b]) ++
    ((List.finRange (auxGraph D cert).m).filterMap fun i =>
      match interpieceArcOpt D cert i with
      | none => none
      | some (s, t) => if s = a then some t else none)
  adj_sum_len := by
    have hsplit : ∀ a : Fin (allMarkersList D cert).length,
        ((match chainNextOpt D cert a with | none => [] | some b => [b]) ++
         ((List.finRange (auxGraph D cert).m).filterMap fun i =>
           match interpieceArcOpt D cert i with
           | none => none
           | some (s, t) => if s = a then some t else none)).length ≤
        1 + ∑ i : Fin (auxGraph D cert).m,
          match interpieceArcOpt D cert i with
          | none => 0
          | some (s, _) => if s = a then 1 else 0 := by
      intro a
      rw [List.length_append]
      have h1 : (match chainNextOpt D cert a with | none => ([] : List _) | some b => [b]).length ≤ 1 := by
        cases chainNextOpt D cert a <;> simp
      have h2 : ((List.finRange (auxGraph D cert).m).filterMap fun i =>
          match interpieceArcOpt D cert i with
          | none => none
          | some (s, t) => if s = a then some t else none).length =
        ∑ i : Fin (auxGraph D cert).m,
          match interpieceArcOpt D cert i with
          | none => 0
          | some (s, _) => if s = a then 1 else 0 := by
        have hgen : ∀ (l : List (Fin (auxGraph D cert).m)),
            (l.filterMap fun i =>
              match interpieceArcOpt D cert i with
              | none => none
              | some (s, t) => if s = a then some t else none).length =
            (l.map fun i =>
              match interpieceArcOpt D cert i with
              | none => 0
              | some (s, _) => if s = a then 1 else 0).sum := by
          intro l
          induction l with
          | nil => simp
          | cons i rest ih =>
            simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
            cases interpieceArcOpt D cert i with
            | none => simpa using ih
            | some p =>
              by_cases hs : p.1 = a
              · simp [hs, ih]; omega
              · simp [hs, ih]
        rw [hgen]
        have htf : (List.finRange (auxGraph D cert).m).toFinset = Finset.univ := by ext i; simp
        rw [← htf, List.sum_toFinset _ (List.nodup_finRange _)]
      omega
    calc (∑ a : Fin (allMarkersList D cert).length,
            ((match chainNextOpt D cert a with | none => [] | some b => [b]) ++
             ((List.finRange (auxGraph D cert).m).filterMap fun i =>
               match interpieceArcOpt D cert i with
               | none => none
               | some (s, t) => if s = a then some t else none)).length)
        ≤ ∑ a : Fin (allMarkersList D cert).length,
            (1 + ∑ i : Fin (auxGraph D cert).m,
              match interpieceArcOpt D cert i with
              | none => 0
              | some (s, _) => if s = a then 1 else 0) :=
          Finset.sum_le_sum fun a _ => hsplit a
      _ = (allMarkersList D cert).length +
            ∑ i : Fin (auxGraph D cert).m, ∑ a : Fin (allMarkersList D cert).length,
              match interpieceArcOpt D cert i with
              | none => 0
              | some (s, _) => if s = a then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one, Finset.sum_comm]
      _ ≤ (allMarkersList D cert).length + (auxGraph D cert).m := by
          apply Nat.add_le_add_left
          calc (∑ i : Fin (auxGraph D cert).m, ∑ a : Fin (allMarkersList D cert).length,
                  match interpieceArcOpt D cert i with
                  | none => 0
                  | some (s, _) => if s = a then 1 else 0)
              ≤ ∑ _i : Fin (auxGraph D cert).m, 1 := by
                apply Finset.sum_le_sum; intro i _
                cases interpieceArcOpt D cert i with
                | none => simp
                | some p => simp [Finset.sum_ite_eq, Finset.mem_univ]
            _ = (auxGraph D cert).m := by simp

/-- Every arc `(a, b)` in `markerDAG` strictly increases numerical time. -/
theorem markerDAG_arc_time_lt (hmst : T.IsMST) {a b : Fin (markerDAG D cert).k}
    (h : b ∈ (markerDAG D cert).adj a) :
    markerTime D cert a < markerTime D cert b := by
  unfold markerDAG at h
  dsimp only at h
  rcases List.mem_append.mp h with h1 | h2
  · cases hcn : chainNextOpt D cert a with
    | none => rw [hcn] at h1; cases h1
    | some x =>
      rw [hcn] at h1
      cases h1 with
      | head => exact chainNextOpt_time_lt D cert a b hcn
      | tail _ ht => cases ht
  · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h2
    cases hia : interpieceArcOpt D cert i with
    | none => rw [hia] at hi; cases hi
    | some p =>
      rw [hia] at hi
      dsimp only at hi
      split_ifs at hi with hs
      · cases hi; subst hs
        exact interpieceArcOpt_time_lt D cert hmst i p.1 p.2 hia

/-- **Lemma 7.6 (`lem:calendar`), Acyclicity**: `markerDAG` is a DAG. -/
theorem markerDAG_isDAG (hmst : T.IsMST) : (markerDAG D cert).IsDAG := by
  have hwalk_lt : ∀ {a c : Fin (markerDAG D cert).k} (p : (markerDAG D cert).Walk a c),
      0 < p.edges → markerTime D cert a < markerTime D cert c := by
    intro a c p
    induction p with
    | nil _ => intro h; simp [Digraph.Walk.edges] at h
    | @cons x₀ y₀ z₀ harc rest ih =>
      intro _
      have h1 := markerDAG_arc_time_lt D cert hmst harc
      cases rest with
      | nil _ => exact h1
      | cons harc' rest' =>
        have h2 := ih (by simp [Digraph.Walk.edges])
        exact lt_trans h1 h2
  intro v p
  by_contra hne
  have hlt := hwalk_lt p (Nat.pos_of_ne_zero hne)
  exact lt_irrefl _ hlt

/-- **Lemma 7.6 (`lem:calendar`), Size bound**: `markerDAG` has `O(N)` vertices and `O(m + N)` arcs. -/
theorem markerDAG_size_le :
    (markerDAG D cert).k ≤ 1056 * G.n ∧ (markerDAG D cert).l ≤ G.m + 1056 * G.n := by
  have hk := allMarkersList_length_le D cert
  have hm : (auxGraph D cert).m ≤ G.m := auxMultigraph_m_le D cert
  exact ⟨hk, by change (allMarkersList D cert).length + (auxGraph D cert).m ≤ G.m + 1056 * G.n; omega⟩

/-- Bundled calendar, width, atom, and marker-DAG data produced by Section 7.3 (Lemma 7.6). -/
structure AuxiliaryCalendarData (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (b : ℕ) (D : OwnerDecomp G T b)
    (cert : RouteCertificate (projectedPivotGraph D)) where
  dag : Digraph
  dag_eq : dag = markerDAG D cert
  dag_isDAG : dag.IsDAG
  topoOrder : List (Fin dag.k)
  topoOrder_perm : topoOrder.Perm (List.finRange dag.k)
  topoOrder_valid : ∀ u v : Fin dag.k, v ∈ dag.adj u → topoOrder.idxOf u < topoOrder.idxOf v
  totalGridPoints_le : (∑ c ∈ graphPieceReps D cert, gridLen D cert c) ≤ 21 * G.n
  totalCells_le :
    (∑ c ∈ graphPieceReps D cert, ∑ k ∈ occupiedWidths D cert c, cellCount D cert c k) ≤ 528 * G.n
  atom_card_lt : ∀ x : Fin (auxGraph D cert).n, x ≠ auxRoot D cert → (atomOf D cert x).card < b
  dag_size_le : dag.k ≤ 1056 * G.n ∧ dag.l ≤ G.m + 1056 * G.n

/-- Constructive calendar, grid, atom, and marker-DAG builder in `Comp` (Lemma 7.6),
accounting for:
1. Overlap-edge classification & piece BFS (`O(m + N)` ops).
2. Dyadic grid generation (`O(∑ gridLen) = O(N)` real additions).
3. Piece-spanning-tree finger binary search for `(q_v, U_v^+)` (`O(N * (1 + log log(b + 4)))` ops).
4. Width-cell counting and coarse-to-fine marker merging (`O(∑ cellCount) = O(N)` ops).
5. Atom extraction, interpiece arc registration, and Kahn topological sort `topoSortDAG`
   (`O(m + N)` ops). -/
noncomputable def buildCalendars (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (b : ℕ) (D : OwnerDecomp G T b)
    (cert : RouteCertificate (projectedPivotGraph D)) :
    Comp (AuxiliaryCalendarData G T hmst b D cert) :=
  let fingerFuel := 1 + Nat.clog 2 (Nat.clog 2 (16 * (b + 1) + 2) + 8)
  let tc := topoSortDAG (markerDAG D cert) (markerDAG_isDAG D cert hmst)
  -- 1. Overlap test on auxiliary edges & graph/tree-piece BFS (`O(m + N)` ops).
  Comp.bind (Comp.emitN .realCompare (8 * (auxGraph D cert).m + 16 * (auxGraph D cert).n) ()) fun _ =>
    -- 2. Generate dyadic grids across all graph pieces (`O(∑ gridLen)` real doublings).
    Comp.bind (Comp.emitN .realAdd (2 * ∑ c ∈ graphPieceReps D cert, gridLen D cert c) ()) fun _ =>
      -- 3. Finger binary search for `q_v` and `U_v^+` along piece spanning trees (`O(N * fingerFuel)`).
      Comp.bind (Comp.emitN .realCompare (8 * (auxGraph D cert).n * fingerFuel) ()) fun _ =>
        -- 4. Cell generation & coarse-to-fine marker merging (`O(∑ cellCount + N)` ops).
        Comp.bind (Comp.emitN .wordAdd
            (4 * (∑ c ∈ graphPieceReps D cert, ∑ k ∈ occupiedWidths D cert c, cellCount D cert c k) +
              4 * (auxGraph D cert).n) ()) fun _ =>
          -- 5. Atom extraction, interpiece arc wiring, and topological sort of `markerDAG`.
          Comp.bind (Comp.emitN .realCompare (4 * (auxGraph D cert).m + 8 * (auxGraph D cert).n) ()) fun _ =>
            Comp.bind tc fun _ =>
              Comp.pure
                { dag := markerDAG D cert
                  dag_eq := rfl
                  dag_isDAG := markerDAG_isDAG D cert hmst
                  topoOrder := tc.val
                  topoOrder_perm := (topoSortDAG_correct (markerDAG D cert) (markerDAG_isDAG D cert hmst)).1
                  topoOrder_valid := (topoSortDAG_correct (markerDAG D cert) (markerDAG_isDAG D cert hmst)).2
                  totalGridPoints_le := sum_gridLen_le D cert
                  totalCells_le := total_cells_le D cert
                  atom_card_lt := fun _ hx => (atom_properties D cert hmst hx).2.1
                  dag_size_le := markerDAG_size_le D cert }

/-- **Lemma 7.6 (`lem:calendar`), Deterministic Operation Bound (in `ℕ`)**:
`buildCalendars` runs in `O(m + N * (1 + clog₂(clog₂(16(b+1)+2) + 8)))` operations. -/
theorem buildCalendars_cost_nat_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (b : ℕ) (D : OwnerDecomp G T b)
    (cert : RouteCertificate (projectedPivotGraph D)) :
    (buildCalendars G T hmst b D cert).cost ≤
      20 * G.m + 17000 * G.n +
        8 * G.n * (1 + Nat.clog 2 (Nat.clog 2 (16 * (b + 1) + 2) + 8)) := by
  unfold buildCalendars
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost]
  have hm : (auxGraph D cert).m ≤ G.m := auxMultigraph_m_le D cert
  have hn : (auxGraph D cert).n ≤ G.n := auxN_le_n D
  have hgrid := sum_gridLen_le D cert
  have hcells := total_cells_le D cert
  have htopo := topoSortDAG_cost_le (markerDAG D cert) (markerDAG_isDAG D cert hmst)
  have hdag := markerDAG_size_le D cert
  have hn1 : 1 ≤ G.n := G.n_pos
  have hmul8 : 8 * (auxGraph D cert).n * (1 + Nat.clog 2 (Nat.clog 2 (16 * (b + 1) + 2) + 8)) ≤
      8 * G.n * (1 + Nat.clog 2 (Nat.clog 2 (16 * (b + 1) + 2) + 8)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hn)
  change 8 * (auxGraph D cert).m + 16 * (auxGraph D cert).n +
    (2 * (∑ c ∈ graphPieceReps D cert, gridLen D cert c) +
      (8 * (auxGraph D cert).n * (1 + Nat.clog 2 (Nat.clog 2 (16 * (b + 1) + 2) + 8)) +
        (4 * (∑ c ∈ graphPieceReps D cert, ∑ k ∈ occupiedWidths D cert c, cellCount D cert c k) +
          4 * (auxGraph D cert).n +
          (4 * (auxGraph D cert).m + 8 * (auxGraph D cert).n +
            ((topoSortDAG (markerDAG D cert) (markerDAG_isDAG D cert hmst)).cost + 0))))) ≤ _
  omega

/-- **Lemma 7.6 (`lem:calendar`), Deterministic Operation Bound (in `ℝ`)**:
`buildCalendars` runs in `O(m + N * (1 + log₂ log₂(b + 4)))` operations. -/
theorem buildCalendars_cost_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (b : ℕ) (D : OwnerDecomp G T b)
    (cert : RouteCertificate (projectedPivotGraph D)) :
    ((buildCalendars G T hmst b D cert).cost : ℝ) ≤
      18000 * ((G.m : ℝ) + (G.n : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)))) := by
  have hnat : ((buildCalendars G T hmst b D cert).cost : ℝ) ≤
      20 * (G.m : ℝ) + 17000 * (G.n : ℝ) +
        8 * (G.n : ℝ) * ((1 + Nat.clog 2 (Nat.clog 2 (16 * (b + 1) + 2) + 8) : ℕ) : ℝ) := by
    exact_mod_cast buildCalendars_cost_nat_le G T hmst b D cert
  have hll := clog_clog_le_logb_logb b D.hb
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)) := by
    have hb4 : (4 : ℝ) < (b : ℝ) + 4 := by
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast D.hb
      linarith
    have hy : (2 : ℝ) ≤ Real.logb 2 ((b : ℝ) + 4) := by
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
        _ ≤ Real.logb 2 ((b : ℝ) + 4) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num)
              (by linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num])
    have hly : (0 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  have hn_nn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  nlinarith

end MarkerDAGAndBuild

end SSSP.Auxiliary
