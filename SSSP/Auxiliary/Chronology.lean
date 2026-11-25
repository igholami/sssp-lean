import SSSP.Auxiliary.OwnerCoordinate
import SSSP.Auxiliary.Calendars
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Chronology of External Offers (Section 7.4: Lemma 7.8 / `lem:chronology`)

Formalizes:
1. Public helper lemmas on auxiliary atoms (`atomOf`, `atomRep`, `atomReps`, pairwise disjointness,
   partition of `nonRootVerts`).
2. Cell indices and marker coordinates (`cellIndex`, `cellStartCoord`, `cellEndCoord`,
   `cellStartMarker`, `cellEndMarker`) and topological ordering along `markerDAG`:
   - `markerDAG_chain_topo_lt`: intra-piece marker chains strictly advance `topoOrder`.
   - `markerDAG_interpiece_topo_lt`: interpiece arcs `U_u^+ → 16 q_v` strictly advance `topoOrder`.
3. **Lemma 7.8 (`lem:chronology`)**:
   - `chronology_diff_piece`: different graph pieces (`16 * auxR u < auxr v`), showing
     `cellEnd u z ≤ U_u^+ < 16 q_v ≤ cellStart v (z + w')`, strict precedence in `topoOrder`,
     and that no tight step travels in the discarded direction (`J_aux u < J_aux v`).
   - `chronology_same_piece`: same graph piece, non-atom edge (`i ∉ atomEdgeSet`, including all
     interatom edges `atomRep u ≠ atomRep v`), showing `w' ≥ 2 * max q_u q_v ≥ q_u + q_v`,
     `cellEnd u z < cellStart v (z + w')`, and strict precedence in `topoOrder`.
   - `chronology_retained_precedes`: every retained non-atom offer arrives strictly before its
     destination cell in `topoOrder`.
   - `chronology_tight_retained` & `direct_root_tight_retained`: every tight non-atom step (and
     every tight direct root edge) is retained within endpoint caps.
-/

set_option autoImplicit false

namespace SSSP.Auxiliary

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

/-! ## Section 1: Public Atom Partition Helpers -/

section AtomPartition

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

theorem atomOf_eq_of_mem {x y : Fin (auxGraph D cert).n} (hy : y ∈ atomOf D cert x) :
    atomOf D cert y = atomOf D cert x := by
  have hxy := (Finset.mem_filter.mp hy).2
  ext z
  simp only [atomOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hyz => reachableIn_trans hxy hyz, fun hxz => reachableIn_trans (reachableIn_symm hxy) hxz⟩

theorem atomRep_mem (x : Fin (auxGraph D cert).n) : atomRep D cert x ∈ atomOf D cert x :=
  ((atomOf D cert x).exists_min_image (fun z => z.val) (atomOf_nonempty D cert x)).choose_spec.1

theorem atomRep_min (x : Fin (auxGraph D cert).n) :
    ∀ y ∈ atomOf D cert x, (atomRep D cert x).val ≤ y.val :=
  ((atomOf D cert x).exists_min_image (fun z => z.val) (atomOf_nonempty D cert x)).choose_spec.2

theorem atomRep_eq_of_mem {x y : Fin (auxGraph D cert).n} (hy : y ∈ atomOf D cert x) :
    atomRep D cert y = atomRep D cert x := by
  have heq := atomOf_eq_of_mem D cert hy
  have h1 := atomRep_min D cert x (atomRep D cert y) (heq ▸ atomRep_mem D cert y)
  have h2 := atomRep_min D cert y (atomRep D cert x) (heq.symm ▸ atomRep_mem D cert x)
  exact Fin.ext (le_antisymm h2 h1)

theorem atomRep_eq_iff (x y : Fin (auxGraph D cert).n) :
    atomRep D cert x = atomRep D cert y ↔ y ∈ atomOf D cert x := by
  constructor
  · intro h
    have h1 := atomRep_mem D cert x
    have h2 := atomRep_mem D cert y
    rw [h] at h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      reachableIn_trans (Finset.mem_filter.mp h1).2 (reachableIn_symm (Finset.mem_filter.mp h2).2)⟩
  · intro hy; exact (atomRep_eq_of_mem D cert hy).symm

theorem atomRep_idemp (x : Fin (auxGraph D cert).n) :
    atomRep D cert (atomRep D cert x) = atomRep D cert x :=
  atomRep_eq_of_mem D cert (atomRep_mem D cert x)

theorem mem_atomOf_atomRep (x : Fin (auxGraph D cert).n) :
    x ∈ atomOf D cert (atomRep D cert x) :=
  (atomRep_eq_iff D cert _ _).mp (atomRep_idemp D cert x)

theorem atomRep_mem_atomReps {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert) :
    atomRep D cert x ∈ atomReps D cert :=
  Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert x).mpr hx)

theorem atomReps_subset_nonRoot (hmst : T.IsMST) :
    atomReps D cert ⊆ nonRootVerts D cert := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
  exact (mem_nonRootVerts_iff D cert _).mpr
    ((atom_properties D cert hmst ((mem_nonRootVerts_iff D cert x).mp hx)).1 _ (atomRep_mem D cert x)).1

theorem atomRep_ne_root (hmst : T.IsMST) {r : Fin (auxGraph D cert).n} (hr : r ∈ atomReps D cert) :
    r ≠ auxRoot D cert :=
  (mem_nonRootVerts_iff D cert r).mp (atomReps_subset_nonRoot D cert hmst hr)

theorem atomOf_pairwiseDisjoint :
    Set.PairwiseDisjoint (atomReps D cert : Set (Fin (auxGraph D cert).n)) (atomOf D cert) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hr₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hr₂
  have h1 := atomRep_eq_of_mem D cert hz₁
  have h2 := atomRep_eq_of_mem D cert hz₂
  rw [atomRep_idemp] at h1 h2
  exact hne (h1.symm.trans h2)

theorem biUnion_atomOf_eq_nonRoot (hmst : T.IsMST) :
    (atomReps D cert).biUnion (atomOf D cert) = nonRootVerts D cert := by
  ext z
  simp only [Finset.mem_biUnion, mem_nonRootVerts_iff]
  constructor
  · rintro ⟨r, hr, hzr⟩
    exact ((atom_properties D cert hmst (atomRep_ne_root D cert hmst hr)).1 z hzr).1
  · intro hz
    exact ⟨atomRep D cert z, atomRep_mem_atomReps D cert hz, mem_atomOf_atomRep D cert z⟩

theorem sum_atom_card_le (hmst : T.IsMST) :
    (∑ r ∈ atomReps D cert, (atomOf D cert r).card) ≤ G.n := by
  rw [← Finset.card_biUnion (atomOf_pairwiseDisjoint D cert), biUnion_atomOf_eq_nonRoot D cert hmst]
  exact nonRootVerts_card_le D cert

/-- Any edge connecting two vertices in distinct atoms cannot belong to `atomEdgeSet`. -/
theorem not_mem_atomEdgeSet_of_atomRep_ne {u v : Fin (auxGraph D cert).n}
    {i : Fin (auxGraph D cert).m}
    (hstep : (auxGraph D cert).toMultigraph.EdgeStep u v i)
    (hne : atomRep D cert u ≠ atomRep D cert v) :
    i ∉ atomEdgeSet D cert := by
  intro hi
  have hv : v ∈ atomOf D cert u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, reachableIn_of_edge hi hstep⟩
  exact hne ((atomRep_eq_iff D cert u v).mpr hv)

/-- Every vertex in `atomOf D cert r` shares `r`'s width index `qIdx`. -/
theorem qIdx_eq_of_mem_atom (hmst : T.IsMST) {r x : Fin (auxGraph D cert).n}
    (hr : r ≠ auxRoot D cert) (hx : x ∈ atomOf D cert r) :
    qIdx D cert x = qIdx D cert r := by
  have hprops := (atom_properties D cert hmst hr).1 x hx
  unfold qIdx
  rw [hprops.2.1, hprops.2.2.1]

end AtomPartition

/-! ## Section 2: Marker DAG Ordering Along Piece Chains and Interpiece Arcs -/

section MarkerOrdering

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

theorem graphPieceRep_mem_reps {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert) :
    graphPieceRep D cert x ∈ graphPieceReps D cert :=
  Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert x).mpr hx)

theorem mem_graphPieceOf_self_rep (x : Fin (auxGraph D cert).n) :
    x ∈ graphPieceOf D cert (graphPieceRep D cert x) :=
  (graphPieceRep_eq_iff D cert _ _).mp (graphPieceRep_idemp D cert x)

/-- Along a graph piece's sorted chain `pieceChain c`, consecutive elements form direct arcs in
`markerDAG D cert`. -/
theorem chainNextOpt_of_pieceChain {c : Fin (auxGraph D cert).n}
    (hc : c ∈ graphPieceReps D cert) (p : ℕ) (hp : p + 1 < (pieceChain D cert c).length) :
    let m1 := (pieceChain D cert c)[p]'(by omega)
    let m2 := (pieceChain D cert c)[p + 1]'hp
    have hm1 : m1 ∈ pieceMarkerCoords D cert c := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hm2 : m2 ∈ pieceMarkerCoords D cert c := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    markerIdx D cert c m2 ⟨hc, hm2⟩ ∈
      (markerDAG D cert).adj (markerIdx D cert c m1 ⟨hc, hm1⟩) := by
  intro m1 m2 hm1 hm2
  unfold markerDAG
  dsimp only
  apply List.mem_append_left
  have hget_idx :
      (allMarkersList D cert)[(markerIdx D cert c m1 ⟨hc, hm1⟩).val]'(markerIdx D cert c m1 ⟨hc, hm1⟩).isLt =
      (c, m1) := by
    unfold markerIdx
    exact List.getElem_idxOf _
  have hnd_ch : (pieceChain D cert c).Nodup := Finset.sort_nodup (pieceMarkerCoords D cert c) (· ≤ ·)
  have hpos : (pieceChain D cert c).idxOf m1 = p :=
    List.Nodup.idxOf_getElem hnd_ch p (by omega)
  have hcn : chainNextOpt D cert (markerIdx D cert c m1 ⟨hc, hm1⟩) =
      some (markerIdx D cert c m2 ⟨hc, hm2⟩) := by
    have haux : ∀ (x : Fin (auxGraph D cert).n × ℕ), x = (c, m1) →
        ∀ (hx_mem : x ∈ allMarkersList D cert),
        (if hlt : (pieceChain D cert x.1).idxOf x.2 + 1 < (pieceChain D cert x.1).length then
          some (markerIdx D cert x.1 ((pieceChain D cert x.1)[(pieceChain D cert x.1).idxOf x.2 + 1]'hlt)
            ⟨((mem_allMarkersList_iff D cert x.1 x.2).mp hx_mem).1,
             (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)⟩)
        else none) = some (markerIdx D cert c m2 ⟨hc, hm2⟩) := by
      rintro _ rfl _
      dsimp only
      rw [dif_pos (by rw [hpos]; exact hp)]
      congr 1
      unfold markerIdx
      apply Fin.ext
      dsimp only
      have heq_m : (pieceChain D cert c)[(pieceChain D cert c).idxOf m1 + 1]'(by rw [hpos]; exact hp) = m2 := by
        simp only [m2, hpos]
      rw [heq_m]
    exact haux _ hget_idx (List.getElem_mem _)
  rw [hcn]
  exact List.mem_singleton_self _

/-- In any valid topological ordering of `markerDAG D cert`, strictly increasing coordinates inside
the same graph piece strictly increase topological index. -/
theorem markerDAG_chain_topo_lt {topoOrder : List (Fin (markerDAG D cert).k)}
    (htopo : ∀ u v : Fin (markerDAG D cert).k, v ∈ (markerDAG D cert).adj u →
      topoOrder.idxOf u < topoOrder.idxOf v)
    {c : Fin (auxGraph D cert).n} (hc : c ∈ graphPieceReps D cert)
    {m1 m2 : ℕ} (hm1 : m1 ∈ pieceMarkerCoords D cert c) (hm2 : m2 ∈ pieceMarkerCoords D cert c)
    (hlt : m1 < m2) :
    topoOrder.idxOf (markerIdx D cert c m1 ⟨hc, hm1⟩) <
      topoOrder.idxOf (markerIdx D cert c m2 ⟨hc, hm2⟩) := by
  set ch := pieceChain D cert c
  have hm1_ch : m1 ∈ ch := (Finset.mem_sort (· ≤ ·)).mpr hm1
  have hm2_ch : m2 ∈ ch := (Finset.mem_sort (· ≤ ·)).mpr hm2
  set p1 := ch.idxOf m1
  set p2 := ch.idxOf m2
  have hp1_lt : p1 < ch.length := List.idxOf_lt_length_iff.mpr hm1_ch
  have hp2_lt : p2 < ch.length := List.idxOf_lt_length_iff.mpr hm2_ch
  have hch_strict := pieceChain_strictMono D cert c
  have hp1_lt_p2 : p1 < p2 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have : m1 = m2 := by
        have h1 := List.getElem_idxOf hp1_lt
        have h2 := List.getElem_idxOf hp2_lt
        have hget_eq : ch[p2]'hp2_lt = ch[p1]'hp1_lt := by simp [heq]
        exact h1.symm.trans (hget_eq.symm.trans h2)
      omega
    · have := List.pairwise_iff_getElem.mp hch_strict p2 p1 hp2_lt hp1_lt hgt
      rw [List.getElem_idxOf hp2_lt, List.getElem_idxOf hp1_lt] at this
      omega
  have hstep : ∀ (d : ℕ) (hd : p1 + d + 1 < ch.length),
      topoOrder.idxOf (markerIdx D cert c m1 ⟨hc, hm1⟩) <
        topoOrder.idxOf (markerIdx D cert c (ch[p1 + d + 1]'hd)
          ⟨hc, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩) := by
    intro d
    induction d with
    | zero =>
      intro hlt1
      have harc := chainNextOpt_of_pieceChain D cert hc p1 hlt1
      have hget1 : ch[p1]'hp1_lt = m1 := List.getElem_idxOf hp1_lt
      have hidx_eq :
          markerIdx D cert c (ch[p1]'hp1_lt) ⟨hc, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩ =
          markerIdx D cert c m1 ⟨hc, hm1⟩ := by
        unfold markerIdx; ext; simp [hget1]
      rw [← hidx_eq]
      exact htopo _ _ harc
    | succ d ih =>
      intro hlt2
      have hprev := ih (by omega)
      have harc := chainNextOpt_of_pieceChain D cert hc (p1 + d + 1) (by omega)
      exact lt_trans hprev (htopo _ _ harc)
  have hres := hstep (p2 - p1 - 1) (by omega)
  have hget2 : ch[p1 + (p2 - p1 - 1) + 1]'(by omega) = m2 := by
    have heq : p1 + (p2 - p1 - 1) + 1 = p2 := by omega
    conv_lhs => rw [show ch[p1 + (p2 - p1 - 1) + 1]'(by omega) = ch[p2]'hp2_lt by congr 1]
    exact List.getElem_idxOf hp2_lt
  have hidx2_eq :
      markerIdx D cert c (ch[p1 + (p2 - p1 - 1) + 1]'(by omega))
        ⟨hc, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩ =
      markerIdx D cert c m2 ⟨hc, hm2⟩ := by
    unfold markerIdx; ext; simp [hget2]
  rwa [hidx2_eq] at hres

theorem markerDAG_chain_topo_le {topoOrder : List (Fin (markerDAG D cert).k)}
    (htopo : ∀ u v : Fin (markerDAG D cert).k, v ∈ (markerDAG D cert).adj u →
      topoOrder.idxOf u < topoOrder.idxOf v)
    {c : Fin (auxGraph D cert).n} (hc : c ∈ graphPieceReps D cert)
    {m1 m2 : ℕ} (hm1 : m1 ∈ pieceMarkerCoords D cert c) (hm2 : m2 ∈ pieceMarkerCoords D cert c)
    (hle : m1 ≤ m2) :
    topoOrder.idxOf (markerIdx D cert c m1 ⟨hc, hm1⟩) ≤
      topoOrder.idxOf (markerIdx D cert c m2 ⟨hc, hm2⟩) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (markerDAG_chain_topo_lt D cert htopo hc hm1 hm2 hlt)

/-- An interpiece edge `i` connecting `u` and `v` in distinct graph pieces with `16 * auxR u < auxr v`
creates a direct arc `U_u^+ → 16 q_v` in `markerDAG D cert`. -/
theorem markerDAG_interpiece_arc {u v : Fin (auxGraph D cert).n} {i : Fin (auxGraph D cert).m}
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hstep : (auxGraph D cert).toMultigraph.EdgeStep u v i)
    (hdiff : graphPieceRep D cert u ≠ graphPieceRep D cert v)
    (hgap : 16 * auxR D cert u < auxr D cert v) :
    let cu := graphPieceRep D cert u
    let cv := graphPieceRep D cert v
    have hcu : cu ∈ graphPieceReps D cert := graphPieceRep_mem_reps D cert hu
    have hcv : cv ∈ graphPieceReps D cert := graphPieceRep_mem_reps D cert hv
    markerIdx D cert cv (16 * 2 ^ qIdx D cert v) ⟨hcv, sixteen_qIdx_mem_pieceMarkerCoords D cert hv⟩ ∈
      (markerDAG D cert).adj
        (markerIdx D cert cu (2 ^ uIdx D cert u) ⟨hcu, uIdx_pow_mem_pieceMarkerCoords D cert hu⟩) := by
  intro cu cv hcu hcv
  have hno_rev : ¬ (16 * auxR D cert v < auxr D cert u) := by
    have hru := auxr_le_auxR D cert u
    have hrv := auxr_le_auxR D cert v
    have hRu_pos := auxR_pos_of_ne_root D cert hu
    linarith
  have hopt : interpieceArcOpt D cert i =
      some (markerIdx D cert cu (2 ^ uIdx D cert u) ⟨hcu, uIdx_pow_mem_pieceMarkerCoords D cert hu⟩,
            markerIdx D cert cv (16 * 2 ^ qIdx D cert v) ⟨hcv, sixteen_qIdx_mem_pieceMarkerCoords D cert hv⟩) := by
    unfold interpieceArcOpt
    rcases hstep with ⟨hu_eq, hv_eq⟩ | ⟨hv_eq, hu_eq⟩
    · simp only [hu_eq, hv_eq, hu, hv, hdiff, ne_eq, not_false_eq_true, and_self, ↓reduceDIte,
        hgap, ↓reduceIte]; rfl
    · have hdiff' : graphPieceRep D cert v ≠ graphPieceRep D cert u := hdiff.symm
      simp only [hu_eq, hv_eq, hu, hv, hdiff', ne_eq, not_false_eq_true, and_self, ↓reduceDIte,
        hno_rev, ↓reduceIte]; rfl
  unfold markerDAG
  dsimp only
  apply List.mem_append_right
  rw [List.mem_filterMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  rw [hopt]
  simp

theorem markerDAG_interpiece_topo_lt {topoOrder : List (Fin (markerDAG D cert).k)}
    (htopo : ∀ u v : Fin (markerDAG D cert).k, v ∈ (markerDAG D cert).adj u →
      topoOrder.idxOf u < topoOrder.idxOf v)
    {u v : Fin (auxGraph D cert).n} {i : Fin (auxGraph D cert).m}
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hstep : (auxGraph D cert).toMultigraph.EdgeStep u v i)
    (hdiff : graphPieceRep D cert u ≠ graphPieceRep D cert v)
    (hgap : 16 * auxR D cert u < auxr D cert v) :
    let cu := graphPieceRep D cert u
    let cv := graphPieceRep D cert v
    have hcu : cu ∈ graphPieceReps D cert := graphPieceRep_mem_reps D cert hu
    have hcv : cv ∈ graphPieceReps D cert := graphPieceRep_mem_reps D cert hv
    topoOrder.idxOf
        (markerIdx D cert cu (2 ^ uIdx D cert u) ⟨hcu, uIdx_pow_mem_pieceMarkerCoords D cert hu⟩) <
      topoOrder.idxOf
        (markerIdx D cert cv (16 * 2 ^ qIdx D cert v) ⟨hcv, sixteen_qIdx_mem_pieceMarkerCoords D cert hv⟩) :=
  htopo _ _ (markerDAG_interpiece_arc D cert hu hv hstep hdiff hgap)

end MarkerOrdering

/-! ## Section 3: Width Cell Coordinates and Marker Placement -/

section CellCoords

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Width-`q_x` cell index containing timestamp `t`: `⌊t / q_x⌋`. -/
noncomputable def cellIndex (x : Fin (auxGraph D cert).n) (t : ℝ) : ℕ :=
  Nat.floor (t / qVal D cert x)

/-- Integer marker coordinate (in units of `gridOrigin (graphPieceRep x)`) of the left endpoint
of the width-`q_x` cell containing `t`. -/
noncomputable def cellStartCoord (x : Fin (auxGraph D cert).n) (t : ℝ) : ℕ :=
  cellIndex D cert x t * 2 ^ (qIdx D cert x)

/-- Integer marker coordinate of the right endpoint of the width-`q_x` cell containing `t`. -/
noncomputable def cellEndCoord (x : Fin (auxGraph D cert).n) (t : ℝ) : ℕ :=
  (cellIndex D cert x t + 1) * 2 ^ (qIdx D cert x)

theorem cellStartCoord_lt_cellEndCoord (x : Fin (auxGraph D cert).n) (t : ℝ) :
    cellStartCoord D cert x t < cellEndCoord D cert x t := by
  unfold cellStartCoord cellEndCoord
  have hpos : 0 < 2 ^ qIdx D cert x := pow_pos (by norm_num) _
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos

theorem cellIndex_bounds {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    {t : ℝ} (ht0 : 0 ≤ t) :
    (cellIndex D cert x t : ℝ) * qVal D cert x ≤ t ∧
      t < ((cellIndex D cert x t + 1 : ℕ) : ℝ) * qVal D cert x := by
  have hq := qVal_pos D cert hx
  have hdiv0 : 0 ≤ t / qVal D cert x := div_nonneg ht0 (le_of_lt hq)
  unfold cellIndex
  refine ⟨(le_div_iff₀ hq).mp (Nat.floor_le hdiv0), ?_⟩
  have hlt := Nat.lt_floor_add_one (t / qVal D cert x)
  push_cast
  exact (div_lt_iff₀ hq).mp hlt

theorem cellStartCoord_time {x : Fin (auxGraph D cert).n} (t : ℝ) :
    (cellStartCoord D cert x t : ℝ) * gridOrigin D cert (graphPieceRep D cert x) =
      (cellIndex D cert x t : ℝ) * qVal D cert x := by
  unfold cellStartCoord qVal gridVal
  push_cast
  ring

theorem cellEndCoord_time {x : Fin (auxGraph D cert).n} (t : ℝ) :
    (cellEndCoord D cert x t : ℝ) * gridOrigin D cert (graphPieceRep D cert x) =
      ((cellIndex D cert x t + 1 : ℕ) : ℝ) * qVal D cert x := by
  unfold cellEndCoord qVal gridVal
  push_cast
  ring

theorem cellIndex_lt_uPow {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    {t : ℝ} (htR : t ≤ auxR D cert x) :
    cellIndex D cert x t < 2 ^ (uIdx D cert x - qIdx D cert x) := by
  have hq_pos := qVal_pos D cert hx
  have hq_le_u : qIdx D cert x ≤ uIdx D cert x := by
    have := qIdx_add_five_lt_uIdx D cert hx; omega
  have ht_lt_u : t < uVal D cert x := lt_of_le_of_lt htR (uVal_bounds D cert hx).1
  have hu_eq : uVal D cert x = (2 : ℝ) ^ (uIdx D cert x - qIdx D cert x) * qVal D cert x := by
    unfold uVal qVal gridVal
    have hadd : uIdx D cert x - qIdx D cert x + qIdx D cert x = uIdx D cert x :=
      Nat.sub_add_cancel hq_le_u
    rw [← mul_assoc, ← pow_add, hadd]
  have hdiv_lt : t / qVal D cert x < ((2 ^ (uIdx D cert x - qIdx D cert x) : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hq_pos]
    push_cast
    linarith
  by_cases hneg : t / qVal D cert x < 0
  · have hfl0 : cellIndex D cert x t = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [hfl0]; exact pow_pos (by norm_num) _
  · push Not at hneg
    have hfl_le : (cellIndex D cert x t : ℝ) ≤ t / qVal D cert x := Nat.floor_le hneg
    have hltR : (cellIndex D cert x t : ℝ) < ((2 ^ (uIdx D cert x - qIdx D cert x) : ℕ) : ℝ) :=
      lt_of_le_of_lt hfl_le hdiv_lt
    exact_mod_cast hltR

theorem cellIndex_lt_cellCount {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    {t : ℝ} (htR : t ≤ auxR D cert x) :
    cellIndex D cert x t < cellCount D cert (graphPieceRep D cert x) (qIdx D cert x) := by
  set c := graphPieceRep D cert x
  have hxC := mem_graphPieceOf_self_rep D cert x
  have hx_pw : x ∈ pieceWidthVerts D cert c (qIdx D cert x) :=
    Finset.mem_filter.mpr ⟨hxC, rfl⟩
  have hne : (pieceWidthVerts D cert c (qIdx D cert x)).Nonempty := ⟨x, hx_pw⟩
  have hle_sup : uIdx D cert x ≤ (pieceWidthVerts D cert c (qIdx D cert x)).sup (uIdx D cert) :=
    Finset.le_sup (f := uIdx D cert) hx_pw
  have hpow : 2 ^ (uIdx D cert x - qIdx D cert x) ≤
      2 ^ ((pieceWidthVerts D cert c (qIdx D cert x)).sup (uIdx D cert) - qIdx D cert x) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hle_sup _)
  simp only [cellCount, hne, ↓reduceIte]
  exact lt_of_lt_of_le (cellIndex_lt_uPow D cert hx htR) hpow

theorem cellEndCoord_le_uIdx_pow {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    {t : ℝ} (htR : t ≤ auxR D cert x) :
    cellEndCoord D cert x t ≤ 2 ^ (uIdx D cert x) := by
  have hlt := cellIndex_lt_uPow D cert hx htR
  have hq_le_u : qIdx D cert x ≤ uIdx D cert x := by
    have := qIdx_add_five_lt_uIdx D cert hx; omega
  unfold cellEndCoord
  calc (cellIndex D cert x t + 1) * 2 ^ qIdx D cert x
      ≤ 2 ^ (uIdx D cert x - qIdx D cert x) * 2 ^ qIdx D cert x :=
        Nat.mul_le_mul_right _ hlt
    _ = 2 ^ (uIdx D cert x - qIdx D cert x + qIdx D cert x) := (pow_add 2 _ _).symm
    _ = 2 ^ uIdx D cert x := by rw [Nat.sub_add_cancel hq_le_u]

theorem cellStartCoord_mem_pieceMarkerCoords {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    {t : ℝ} (htR : t ≤ auxR D cert x) :
    cellStartCoord D cert x t ∈ pieceMarkerCoords D cert (graphPieceRep D cert x) := by
  have hk_occ : qIdx D cert x ∈ occupiedWidths D cert (graphPieceRep D cert x) :=
    Finset.mem_image_of_mem _ (mem_graphPieceOf_self_rep D cert x)
  refine Finset.mem_biUnion.mpr ⟨qIdx D cert x, hk_occ, Finset.mem_image.mpr
    ⟨cellIndex D cert x t, Finset.mem_range.mpr ?_, rfl⟩⟩
  have hlt := cellIndex_lt_cellCount D cert hx htR
  omega

theorem cellEndCoord_mem_pieceMarkerCoords {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    {t : ℝ} (htR : t ≤ auxR D cert x) :
    cellEndCoord D cert x t ∈ pieceMarkerCoords D cert (graphPieceRep D cert x) := by
  have hk_occ : qIdx D cert x ∈ occupiedWidths D cert (graphPieceRep D cert x) :=
    Finset.mem_image_of_mem _ (mem_graphPieceOf_self_rep D cert x)
  refine Finset.mem_biUnion.mpr ⟨qIdx D cert x, hk_occ, Finset.mem_image.mpr
    ⟨cellIndex D cert x t + 1, Finset.mem_range.mpr ?_, rfl⟩⟩
  have hlt := cellIndex_lt_cellCount D cert hx htR
  omega

/-- Marker DAG vertex of the left endpoint of the cell containing `t ≤ R_x`. -/
noncomputable def cellStartMarker {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    {t : ℝ} (htR : t ≤ auxR D cert x) : Fin (markerDAG D cert).k :=
  markerIdx D cert (graphPieceRep D cert x) (cellStartCoord D cert x t)
    ⟨graphPieceRep_mem_reps D cert hx, cellStartCoord_mem_pieceMarkerCoords D cert hx htR⟩

/-- Marker DAG vertex of the right endpoint of the cell containing `t ≤ R_x`. -/
noncomputable def cellEndMarker {x : Fin (auxGraph D cert).n} (hx : x ≠ auxRoot D cert)
    {t : ℝ} (htR : t ≤ auxR D cert x) : Fin (markerDAG D cert).k :=
  markerIdx D cert (graphPieceRep D cert x) (cellEndCoord D cert x t)
    ⟨graphPieceRep_mem_reps D cert hx, cellEndCoord_mem_pieceMarkerCoords D cert hx htR⟩

end CellCoords

/-! ## Section 4: Lemma 7.8 (`lem:chronology`) — Time Order of External Offers -/

section LemmaChronology

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Allowed external-exit orientation: both directions within the same graph piece, and only
smaller-range to larger-range (`16 * R_u < r_v`) across distinct graph pieces. -/
def interatomDirectionAllowed (u v : Fin (auxGraph D cert).n) : Prop :=
  graphPieceRep D cert u = graphPieceRep D cert v ∨ 16 * auxR D cert u < auxr D cert v

/-- Retention condition in Algorithm 6 for a non-atom offer of value `z + w'(i)` along edge `i`
from `u` to `v`: allowed direction and both endpoint caps `z ≤ R_u`, `z + w'(i) ≤ R_v`. -/
def interatomOfferRetained (u v : Fin (auxGraph D cert).n) (i : Fin (auxGraph D cert).m)
    (z : ℝ) : Prop :=
  u ≠ auxRoot D cert ∧
  v ≠ auxRoot D cert ∧
  (auxGraph D cert).toMultigraph.EdgeStep u v i ∧
  i ∉ atomEdgeSet D cert ∧
  interatomDirectionAllowed D cert u v ∧
  0 ≤ z ∧
  z ≤ auxR D cert u ∧
  z + (auxGraph D cert).w i ≤ auxR D cert v

/-- **Lemma 7.8 (`lem:chronology`), Part (a) — Different graph pieces**:
When `u` and `v` lie in distinct graph pieces with `16 * R_u < r_v`, an edge `i` from `u` to `v`
has weight `w' ≥ r_v`, the tail cell ends at or before `U_u^+`, the head cell starts at or after
`16 * q_v`, the interpiece arc `U_u^+ → 16 * q_v` puts the tail cell strictly before the head cell
in `topoOrder`, and no tight step goes in the discarded direction `v → u`. -/
theorem chronology_diff_piece (hmst : T.IsMST)
    {topoOrder : List (Fin (markerDAG D cert).k)}
    (htopo : ∀ a b : Fin (markerDAG D cert).k, b ∈ (markerDAG D cert).adj a →
      topoOrder.idxOf a < topoOrder.idxOf b)
    {u v : Fin (auxGraph D cert).n} {i : Fin (auxGraph D cert).m} {z : ℝ}
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hstep : (auxGraph D cert).toMultigraph.EdgeStep u v i)
    (hdiff : graphPieceRep D cert u ≠ graphPieceRep D cert v)
    (hgap : 16 * auxR D cert u < auxr D cert v)
    (hz0 : 0 ≤ z) (hzu : z ≤ auxR D cert u)
    (hzv : z + (auxGraph D cert).w i ≤ auxR D cert v) :
    let cu := graphPieceRep D cert u
    let cv := graphPieceRep D cert v
    have hcu : cu ∈ graphPieceReps D cert := graphPieceRep_mem_reps D cert hu
    have hcv : cv ∈ graphPieceReps D cert := graphPieceRep_mem_reps D cert hv
    auxr D cert v ≤ (auxGraph D cert).w i ∧
    cellEndCoord D cert u z ≤ 2 ^ uIdx D cert u ∧
    16 * 2 ^ qIdx D cert v ≤ cellStartCoord D cert v (z + (auxGraph D cert).w i) ∧
    topoOrder.idxOf (cellStartMarker D cert hu hzu) <
      topoOrder.idxOf (cellEndMarker D cert hu hzu) ∧
    topoOrder.idxOf (cellEndMarker D cert hu hzu) ≤
      topoOrder.idxOf (markerIdx D cert cu (2 ^ uIdx D cert u) ⟨hcu, uIdx_pow_mem_pieceMarkerCoords D cert hu⟩) ∧
    topoOrder.idxOf (markerIdx D cert cu (2 ^ uIdx D cert u) ⟨hcu, uIdx_pow_mem_pieceMarkerCoords D cert hu⟩) <
      topoOrder.idxOf (markerIdx D cert cv (16 * 2 ^ qIdx D cert v) ⟨hcv, sixteen_qIdx_mem_pieceMarkerCoords D cert hv⟩) ∧
    topoOrder.idxOf (markerIdx D cert cv (16 * 2 ^ qIdx D cert v) ⟨hcv, sixteen_qIdx_mem_pieceMarkerCoords D cert hv⟩) ≤
      topoOrder.idxOf (cellStartMarker D cert hv hzv) ∧
    J_aux D cert u < J_aux D cert v ∧
    J_aux D cert v + (auxGraph D cert).w i ≠ J_aux D cert u := by
  intro cu cv hcu hcv
  -- 1. Lower bound on crossing weight: `r_v ≤ b_{T'}(u, v) ≤ w'(i)`
  have hbt_le_w : b_T (auxMST D cert) u v ≤ (auxGraph D cert).w i :=
    mst_bottleneck_le_edge (auxMST_isMST D cert hmst) hstep
  have htri : auxr D cert v ≤ max (b_T (auxMST D cert) u v) (auxr D cert u) := by
    have h := b_T_triangle (auxMST D cert) v u (auxRoot D cert)
    rw [b_T_comm (auxMST D cert) v u] at h
    exact h
  have hru_lt_rv : auxr D cert u < auxr D cert v := by
    have h1 := auxr_le_auxR D cert u
    have h2 := auxR_pos_of_ne_root D cert hu
    linarith
  have hrv_le_bt : auxr D cert v ≤ b_T (auxMST D cert) u v := by
    rcases le_total (b_T (auxMST D cert) u v) (auxr D cert u) with h | h
    · rw [max_eq_right h] at htri; linarith
    · rw [max_eq_left h] at htri; exact htri
  have hrv_le_w : auxr D cert v ≤ (auxGraph D cert).w i := hrv_le_bt.trans hbt_le_w
  -- 2. Tail cell ends ≤ U_u^+ and head cell starts ≥ 16 q_v
  have htail_le : cellEndCoord D cert u z ≤ 2 ^ uIdx D cert u :=
    cellEndCoord_le_uIdx_pow D cert hu hzu
  have hhead_ge : 16 * 2 ^ qIdx D cert v ≤ cellStartCoord D cert v (z + (auxGraph D cert).w i) := by
    have hqv_pos := qVal_pos D cert hv
    have h32 := (qVal_bounds D cert hv).1
    have h16_le_div : (16 : ℝ) ≤ (z + (auxGraph D cert).w i) / qVal D cert v := by
      rw [le_div_iff₀ hqv_pos]
      linarith
    have h16_le_idx : 16 ≤ cellIndex D cert v (z + (auxGraph D cert).w i) := by
      unfold cellIndex
      exact Nat.le_floor (by exact_mod_cast h16_le_div)
    unfold cellStartCoord
    exact Nat.mul_le_mul_right _ h16_le_idx
  -- 3. Topological ordering chain
  have h1 : topoOrder.idxOf (cellStartMarker D cert hu hzu) <
      topoOrder.idxOf (cellEndMarker D cert hu hzu) :=
    markerDAG_chain_topo_lt D cert htopo hcu
      (cellStartCoord_mem_pieceMarkerCoords D cert hu hzu)
      (cellEndCoord_mem_pieceMarkerCoords D cert hu hzu)
      (cellStartCoord_lt_cellEndCoord D cert u z)
  have h2 : topoOrder.idxOf (cellEndMarker D cert hu hzu) ≤
      topoOrder.idxOf (markerIdx D cert cu (2 ^ uIdx D cert u) ⟨hcu, uIdx_pow_mem_pieceMarkerCoords D cert hu⟩) :=
    markerDAG_chain_topo_le D cert htopo hcu
      (cellEndCoord_mem_pieceMarkerCoords D cert hu hzu)
      (uIdx_pow_mem_pieceMarkerCoords D cert hu)
      htail_le
  have h3 : topoOrder.idxOf (markerIdx D cert cu (2 ^ uIdx D cert u) ⟨hcu, uIdx_pow_mem_pieceMarkerCoords D cert hu⟩) <
      topoOrder.idxOf (markerIdx D cert cv (16 * 2 ^ qIdx D cert v) ⟨hcv, sixteen_qIdx_mem_pieceMarkerCoords D cert hv⟩) :=
    markerDAG_interpiece_topo_lt D cert htopo hu hv hstep hdiff hgap
  have h4 : topoOrder.idxOf (markerIdx D cert cv (16 * 2 ^ qIdx D cert v) ⟨hcv, sixteen_qIdx_mem_pieceMarkerCoords D cert hv⟩) ≤
      topoOrder.idxOf (cellStartMarker D cert hv hzv) :=
    markerDAG_chain_topo_le D cert htopo hcv
      (sixteen_qIdx_mem_pieceMarkerCoords D cert hv)
      (cellStartCoord_mem_pieceMarkerCoords D cert hv hzv)
      hhead_ge
  -- 4. No tight step in the discarded direction `v → u`
  have hJ := (interpiece_J_and_marker_lt D cert hmst hu hv hgap).1
  have hJu_lt_Jv : J_aux D cert u < J_aux D cert v := by linarith
  have hno_tight : J_aux D cert v + (auxGraph D cert).w i ≠ J_aux D cert u := by
    have hw_pos := (auxGraph D cert).w_pos i
    linarith
  exact ⟨hrv_le_w, htail_le, hhead_ge, h1, h2, h3, h4, hJu_lt_Jv, hno_tight⟩

/-- **Lemma 7.8 (`lem:chronology`), Part (b) — Same graph piece**:
For any non-atom edge `i ∉ atomEdgeSet` between non-root vertices `u, v` in the same graph piece
(in particular any edge between distinct atoms in the same graph piece), we have
`w'(i) ≥ 2 * max q_u q_v ≥ q_u + q_v`, the tail cell ends at or before `z + q_u`, the head cell
starts strictly after `z + w'(i) - q_v`, and hence the tail cell strictly precedes the head cell
in the common piece chain and in `topoOrder`. -/
theorem chronology_same_piece
    {topoOrder : List (Fin (markerDAG D cert).k)}
    (htopo : ∀ a b : Fin (markerDAG D cert).k, b ∈ (markerDAG D cert).adj a →
      topoOrder.idxOf a < topoOrder.idxOf b)
    {u v : Fin (auxGraph D cert).n} {i : Fin (auxGraph D cert).m} {z : ℝ}
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hstep : (auxGraph D cert).toMultigraph.EdgeStep u v i)
    (hnotAtom : i ∉ atomEdgeSet D cert)
    (hsame : graphPieceRep D cert u = graphPieceRep D cert v)
    (hz0 : 0 ≤ z) (hzu : z ≤ auxR D cert u)
    (hzv : z + (auxGraph D cert).w i ≤ auxR D cert v) :
    2 * max (qVal D cert u) (qVal D cert v) ≤ (auxGraph D cert).w i ∧
    qVal D cert u + qVal D cert v ≤ (auxGraph D cert).w i ∧
    cellEndCoord D cert u z < cellStartCoord D cert v (z + (auxGraph D cert).w i) ∧
    topoOrder.idxOf (cellStartMarker D cert hu hzu) <
      topoOrder.idxOf (cellEndMarker D cert hu hzu) ∧
    topoOrder.idxOf (cellEndMarker D cert hu hzu) <
      topoOrder.idxOf (cellStartMarker D cert hv hzv) := by
  have hw_ge_max : 2 * max (qVal D cert u) (qVal D cert v) ≤ (auxGraph D cert).w i := by
    by_contra hlt
    push Not at hlt
    apply hnotAtom
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    unfold isAtomEdge
    rcases hstep with ⟨hu_eq, hv_eq⟩ | ⟨hv_eq, hu_eq⟩
    · rw [hu_eq, hv_eq]; exact ⟨hu, hv, hlt⟩
    · rw [hu_eq, hv_eq, max_comm]; exact ⟨hv, hu, hlt⟩
  have hw_ge_sum : qVal D cert u + qVal D cert v ≤ (auxGraph D cert).w i := by
    have h1 := le_max_left (qVal D cert u) (qVal D cert v)
    have h2 := le_max_right (qVal D cert u) (qVal D cert v)
    linarith
  have hbu := cellIndex_bounds D cert hu hz0
  have hzw0 : 0 ≤ z + (auxGraph D cert).w i := by linarith [(auxGraph D cert).w_pos i]
  have hbv := cellIndex_bounds D cert hv hzw0
  -- Compare physical times: `cellEnd u z ≤ z + q_u ≤ z + w' - q_v < cellStart v (z + w')`
  have htime_lt :
      ((cellIndex D cert u z + 1 : ℕ) : ℝ) * qVal D cert u <
        (cellIndex D cert v (z + (auxGraph D cert).w i) : ℝ) * qVal D cert v := by
    push_cast at hbu hbv ⊢
    linarith
  set c := graphPieceRep D cert u
  have hc : c ∈ graphPieceReps D cert := graphPieceRep_mem_reps D cert hu
  have hc_ne : c ≠ auxRoot D cert :=
    (mem_nonRootVerts_iff D cert c).mp (graphPieceReps_subset_nonRoot D cert hc)
  have hgo_pos : 0 < gridOrigin D cert c := gridOrigin_pos D cert hc_ne
  have hcoord_lt : cellEndCoord D cert u z < cellStartCoord D cert v (z + (auxGraph D cert).w i) := by
    have h1 := cellEndCoord_time D cert (x := u) z
    have h2 := cellStartCoord_time D cert (x := v) (z + (auxGraph D cert).w i)
    rw [← hsame] at h2
    have hmul_lt : (cellEndCoord D cert u z : ℝ) * gridOrigin D cert c <
        (cellStartCoord D cert v (z + (auxGraph D cert).w i) : ℝ) * gridOrigin D cert c := by
      rw [h1, h2]; exact htime_lt
    have hR_lt : (cellEndCoord D cert u z : ℝ) <
        (cellStartCoord D cert v (z + (auxGraph D cert).w i) : ℝ) :=
      lt_of_mul_lt_mul_right hmul_lt (le_of_lt hgo_pos)
    exact_mod_cast hR_lt
  have h1 : topoOrder.idxOf (cellStartMarker D cert hu hzu) <
      topoOrder.idxOf (cellEndMarker D cert hu hzu) :=
    markerDAG_chain_topo_lt D cert htopo hc
      (cellStartCoord_mem_pieceMarkerCoords D cert hu hzu)
      (cellEndCoord_mem_pieceMarkerCoords D cert hu hzu)
      (cellStartCoord_lt_cellEndCoord D cert u z)
  have h2 : topoOrder.idxOf (cellEndMarker D cert hu hzu) <
      topoOrder.idxOf (cellStartMarker D cert hv hzv) := by
    have hmv : cellStartCoord D cert v (z + (auxGraph D cert).w i) ∈ pieceMarkerCoords D cert c := by
      have h := cellStartCoord_mem_pieceMarkerCoords D cert hv hzv
      rwa [← hsame] at h
    have hidx_eq : cellStartMarker D cert hv hzv =
        markerIdx D cert c (cellStartCoord D cert v (z + (auxGraph D cert).w i)) ⟨hc, hmv⟩ := by
      unfold cellStartMarker markerIdx
      ext
      dsimp only
      rw [← hsame]
    rw [hidx_eq]
    exact markerDAG_chain_topo_lt D cert htopo hc
      (cellEndCoord_mem_pieceMarkerCoords D cert hu hzu) hmv hcoord_lt
  exact ⟨hw_ge_max, hw_ge_sum, hcoord_lt, h1, h2⟩

/-- **Lemma 7.8 (`lem:chronology`), Unified Precedence**:
Every retained non-atom offer `(u, v, i, z)` puts both the start and the end of `u`'s cell strictly
before the start of `v`'s destination cell in any valid topological ordering of `markerDAG`. -/
theorem chronology_retained_precedes (hmst : T.IsMST)
    {topoOrder : List (Fin (markerDAG D cert).k)}
    (htopo : ∀ a b : Fin (markerDAG D cert).k, b ∈ (markerDAG D cert).adj a →
      topoOrder.idxOf a < topoOrder.idxOf b)
    {u v : Fin (auxGraph D cert).n} {i : Fin (auxGraph D cert).m} {z : ℝ}
    (hret : interatomOfferRetained D cert u v i z) :
    topoOrder.idxOf (cellStartMarker D cert hret.1 hret.2.2.2.2.2.2.1) <
      topoOrder.idxOf (cellStartMarker D cert hret.2.1 hret.2.2.2.2.2.2.2) ∧
    topoOrder.idxOf (cellEndMarker D cert hret.1 hret.2.2.2.2.2.2.1) <
      topoOrder.idxOf (cellStartMarker D cert hret.2.1 hret.2.2.2.2.2.2.2) := by
  obtain ⟨hu, hv, hstep, hnotAtom, hdir, hz0, hzu, hzv⟩ := hret
  by_cases hsame : graphPieceRep D cert u = graphPieceRep D cert v
  · have h := chronology_same_piece D cert htopo hu hv hstep hnotAtom hsame hz0 hzu hzv
    exact ⟨lt_trans h.2.2.2.1 h.2.2.2.2, h.2.2.2.2⟩
  · have hgap : 16 * auxR D cert u < auxr D cert v := hdir.resolve_left hsame
    have h := chronology_diff_piece D cert hmst htopo hu hv hstep hsame hgap hz0 hzu hzv
    have hend_lt : topoOrder.idxOf (cellEndMarker D cert hu hzu) <
        topoOrder.idxOf (cellStartMarker D cert hv hzv) :=
      lt_of_le_of_lt h.2.2.2.2.1 (lt_of_lt_of_le h.2.2.2.2.2.1 h.2.2.2.2.2.2.1)
    exact ⟨lt_trans h.2.2.2.1 hend_lt, hend_lt⟩

/-- **Lemma 7.8 (`lem:chronology`), Tight-Step Retention**:
Every tight non-atom step (`J_aux u + w'(i) = J_aux v`) between non-root vertices is retained
(satisfies the allowed-direction test and both endpoint caps). -/
theorem chronology_tight_retained (hmst : T.IsMST)
    {u v : Fin (auxGraph D cert).n} {i : Fin (auxGraph D cert).m}
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hstep : (auxGraph D cert).toMultigraph.EdgeStep u v i)
    (hnotAtom : i ∉ atomEdgeSet D cert)
    (htight : J_aux D cert u + (auxGraph D cert).w i = J_aux D cert v) :
    interatomOfferRetained D cert u v i (J_aux D cert u) := by
  have hJu := J_aux_sandwich D cert hmst u
  have hJv := J_aux_sandwich D cert hmst v
  have hdir : interatomDirectionAllowed D cert u v := by
    by_cases hsame : graphPieceRep D cert u = graphPieceRep D cert v
    · exact Or.inl hsame
    · right
      have hor : (16 * auxR D cert u < auxr D cert v) ∨ (16 * auxR D cert v < auxr D cert u) := by
        rcases hstep with ⟨hu_eq, hv_eq⟩ | ⟨hv_eq, hu_eq⟩
        · have h := interpiece_edge_orient D cert (hu_eq ▸ hu) (hv_eq ▸ hv)
            (by rw [hu_eq, hv_eq]; exact hsame)
          rwa [hu_eq, hv_eq] at h
        · have h := interpiece_edge_orient D cert (hv_eq ▸ hv) (hu_eq ▸ hu)
            (by rw [hv_eq, hu_eq]; exact Ne.symm hsame)
          rw [hv_eq, hu_eq] at h
          exact h.symm
      rcases hor with h1 | h2
      · exact h1
      · exfalso
        have hw_pos := (auxGraph D cert).w_pos i
        have hRv_nn := auxR_nonneg D cert v
        change auxr D cert u ≤ J_aux D cert u ∧ J_aux D cert u ≤ auxR D cert u ∧ _ at hJu
        change auxr D cert v ≤ J_aux D cert v ∧ J_aux D cert v ≤ auxR D cert v ∧ _ at hJv
        linarith
  refine ⟨hu, hv, hstep, hnotAtom, hdir, J_aux_nonneg D cert u, hJu.2.1, ?_⟩
  rw [htight]; exact hJv.2.1

/-- Tight interatom specialization for vertices in distinct atoms (`atomRep u ≠ atomRep v`). -/
theorem chronology_tight_interatom_retained (hmst : T.IsMST)
    {u v : Fin (auxGraph D cert).n} {i : Fin (auxGraph D cert).m}
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hstep : (auxGraph D cert).toMultigraph.EdgeStep u v i)
    (hneAtom : atomRep D cert u ≠ atomRep D cert v)
    (htight : J_aux D cert u + (auxGraph D cert).w i = J_aux D cert v) :
    interatomOfferRetained D cert u v i (J_aux D cert u) :=
  chronology_tight_retained D cert hmst hu hv hstep
    (not_mem_atomEdgeSet_of_atomRep_ne D cert hstep hneAtom) htight

/-- Direct offers from `auxRoot` that are tight (`w'(i) = J_aux v`) are retained within the head
cap `R_v` and available before the first marker. -/
theorem direct_root_tight_retained (hmst : T.IsMST)
    {v : Fin (auxGraph D cert).n} {i : Fin (auxGraph D cert).m}
    (htight : (auxGraph D cert).w i = J_aux D cert v) :
    (auxGraph D cert).w i ≤ auxR D cert v := by
  rw [htight]
  exact (J_aux_sandwich D cert hmst v).2.1

end LemmaChronology

end SSSP.Auxiliary
