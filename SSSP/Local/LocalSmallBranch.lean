import SSSP.Local.LocalLaminar

/-! # `LocalHierarchyResult` and the small branch of Algorithm 3. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams

/-! ## Section 2: `LocalHierarchyResult` Bundle and Small-Branch Construction (`N ≤ 2 * (L N)^4`) -/

/-- Monadic bind preserving the equality `a = c.val` in the continuation. -/
def _root_.SSSP.Model.Comp.bindWith {α β : Type} (c : Comp α) (f : (a : α) → a = c.val → Comp β) : Comp β :=
  let next := f c.val rfl
  ⟨next.val, c.trace ++ next.trace⟩

@[simp] theorem _root_.SSSP.Model.Comp.bindWith_val {α β : Type} (c : Comp α) (f : (a : α) → a = c.val → Comp β) :
    (c.bindWith f).val = (f c.val rfl).val := rfl

@[simp] theorem _root_.SSSP.Model.Comp.bindWith_cost {α β : Type} (c : Comp α) (f : (a : α) → a = c.val → Comp β) :
    (c.bindWith f).cost = c.cost + (f c.val rfl).cost := List.length_append

/-- Output of Algorithm 3 (`constructLocal`, Lemma 5.10 `lem:base`) for a positive connected
multigraph `G`. -/
structure LocalHierarchyResult (G : PosGraph) where
  D : StateGraph G.toMultigraph
  N_le : D.N ≤ 4 * G.n
  copies_per_vertex_le : ∀ v : Fin G.n, (Finset.univ.filter fun x : Fin D.N => D.proj x = v).card ≤ 4
  M_le : D.M ≤ 8 * G.m + 2 * G.n
  H : OrderedHierarchy D
  c0_eq : H.c0 = 2
  isAnc_root : ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r
  nativeEntry : Fin G.n → Fin D.N
  nativeEntry_proj : ∀ v : Fin G.n, D.proj (nativeEntry v) = v
  geodesic_realized : ∀ (s t : Fin G.n) (p : G.toMultigraph.Walk s t),
    (∀ q : G.toMultigraph.Walk s t, p.len ≤ q.len) →
    ∃ x : Fin D.N, D.proj x = t ∧ ∃ q : D.Walk (nativeEntry s) x, q.len = p.len

section SmallBranch

variable (G : PosGraph)

/-- Single-copy bidirected state graph of `G` (`N = G.n`, `M = 2 * G.m`, `proj = id`). -/
def singleCopyStateGraph : StateGraph G.toMultigraph where
  N := G.n
  M := 2 * G.m
  src := fun i => if h : i.val < G.m then G.u ⟨i.val, h⟩ else G.v ⟨i.val - G.m, by omega⟩
  dst := fun i => if h : i.val < G.m then G.v ⟨i.val, h⟩ else G.u ⟨i.val - G.m, by omega⟩
  len := fun i => if h : i.val < G.m then G.w ⟨i.val, h⟩ else G.w ⟨i.val - G.m, by omega⟩
  len_nonneg := fun i => by split_ifs <;> exact G.w_nonneg _
  proj := id
  arc_feasible := fun i => by
    dsimp only [id]
    split_ifs with h
    · have := G.toMultigraph.dist_le_walk (.cons ⟨i.val, h⟩ (Or.inl ⟨rfl, rfl⟩) (.nil _))
      simpa [Multigraph.Walk.len] using this
    · have := G.toMultigraph.dist_le_walk (.cons ⟨i.val - G.m, by omega⟩ (Or.inr ⟨rfl, rfl⟩) (.nil _))
      simpa [Multigraph.Walk.len] using this
  outAdj := fun x =>
    (List.finRange (2 * G.m)).filter fun i =>
      decide ((if h : i.val < G.m then G.u ⟨i.val, h⟩ else G.v ⟨i.val - G.m, by omega⟩) = x)
  outAdj_mem := fun _ _ => by simp
  outAdj_nodup := fun _ => (List.nodup_finRange _).filter _
  outAdj_sum_len := by
    classical
    let sfn : Fin (2 * G.m) → Fin G.n := fun i =>
      if h : i.val < G.m then G.u ⟨i.val, h⟩ else G.v ⟨i.val - G.m, by omega⟩
    have hcount : ∀ x : Fin G.n,
        ((List.finRange (2 * G.m)).filter fun i => decide (sfn i = x)).length =
        ∑ i : Fin (2 * G.m), if sfn i = x then 1 else 0 := by
      intro x
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      rw [show ((List.finRange _).filter _).toFinset =
        Finset.univ.filter (fun i : Fin (2 * G.m) => sfn i = x) by ext i; simp]
      rw [Finset.card_filter]
    change ∑ x : Fin G.n, ((List.finRange (2 * G.m)).filter fun i => decide (sfn i = x)).length = 2 * G.m
    simp_rw [hcount]; rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]

/-- Lift any physical walk in `G` to a walk of equal length in `singleCopyStateGraph G`. -/
noncomputable def liftWalkToSingleCopy : ∀ {s t : Fin G.n} (p : G.toMultigraph.Walk s t),
    { q : (singleCopyStateGraph G).Walk s t //
      q.len = p.len ∧ ∀ (leW : ℝ → Prop), (∀ e ∈ p.edgeList, leW (G.w e)) →
        StateWalkAllArcs (fun i => leW ((singleCopyStateGraph G).len i)) q }
  | _, _, .nil s => ⟨@StateGraph.Walk.nil _ (singleCopyStateGraph G) s, rfl, fun _ _ => trivial⟩
  | x, _, @Multigraph.Walk.cons _ _ y _ e hstep rest => by
    classical
    obtain ⟨q, hqlen, hqall⟩ := liftWalkToSingleCopy rest
    by_cases hdir : G.u e = x ∧ G.v e = y
    · let idx : Fin (singleCopyStateGraph G).M := ⟨e.val, by change e.val < 2 * G.m; omega⟩
      have hsrc : (singleCopyStateGraph G).src idx = x := by
        simp [singleCopyStateGraph, idx, e.isLt, hdir.1]
      have hdst : (singleCopyStateGraph G).dst idx = y := by
        simp [singleCopyStateGraph, idx, e.isLt, hdir.2]
      have hlen : (singleCopyStateGraph G).len idx = G.w e := by
        simp [singleCopyStateGraph, idx, e.isLt]
      exact ⟨StateGraph.Walk.cons idx hsrc hdst q,
        by simp [StateGraph.Walk.len, Multigraph.Walk.len, hlen, hqlen],
        fun leW hall =>
          ⟨by dsimp only; rw [hlen]; exact hall e List.mem_cons_self,
           hqall leW fun f hf => hall f (List.mem_cons_of_mem _ hf)⟩⟩
    · have hrev : G.u e = y ∧ G.v e = x := hstep.resolve_left hdir
      let idx : Fin (singleCopyStateGraph G).M := ⟨e.val + G.m, by change e.val + G.m < 2 * G.m; omega⟩
      have hnot : ¬ (e.val + G.m < G.m) := by omega
      have hsrc : (singleCopyStateGraph G).src idx = x := by
        simp [singleCopyStateGraph, idx, hnot, hrev.2]
      have hdst : (singleCopyStateGraph G).dst idx = y := by
        simp [singleCopyStateGraph, idx, hnot, hrev.1]
      have hlen : (singleCopyStateGraph G).len idx = G.w e := by
        simp [singleCopyStateGraph, idx, hnot]
      exact ⟨StateGraph.Walk.cons idx hsrc hdst q,
        by simp [StateGraph.Walk.len, Multigraph.Walk.len, hlen, hqlen],
        fun leW hall =>
          ⟨by dsimp only; rw [hlen]; exact hall e List.mem_cons_self,
           hqall leW fun f hf => hall f (List.mem_cons_of_mem _ hf)⟩⟩

/-- Project a walk in `singleCopyStateGraph G` back to a physical walk in `G`. -/
def projectSingleCopyWalk : ∀ {s t : Fin G.n} (q : (singleCopyStateGraph G).Walk s t),
    { p : G.toMultigraph.Walk s t //
      ∀ (leW : ℝ → Prop), StateWalkAllArcs (fun i => leW ((singleCopyStateGraph G).len i)) q →
        ∀ e ∈ p.edgeList, leW (G.w e) }
  | _, _, .nil s => ⟨Multigraph.Walk.nil s, fun _ _ _ he => absurd he List.not_mem_nil⟩
  | x, _, .cons idx hsrc hdst rest =>
    let ⟨p, hpall⟩ := projectSingleCopyWalk rest
    if h : idx.val < G.m then
      let e : Fin G.m := ⟨idx.val, h⟩
      have hst : G.toMultigraph.EdgeStep x _ e := by
        left
        refine ⟨?_, ?_⟩
        · simpa [singleCopyStateGraph, h] using hsrc
        · simpa [singleCopyStateGraph, h] using hdst
      have hlen : (singleCopyStateGraph G).len idx = G.w e := by simp [singleCopyStateGraph, h, e]
      ⟨Multigraph.Walk.cons e hst p, fun leW ⟨h1, h2⟩ f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · rwa [← hlen]
        · exact hpall leW h2 f hf'⟩
    else
      let e : Fin G.m := ⟨idx.val - G.m, by have := idx.isLt; change idx.val < 2 * G.m at this; omega⟩
      have hst : G.toMultigraph.EdgeStep x _ e := by
        right
        refine ⟨?_, ?_⟩
        · simpa [singleCopyStateGraph, h] using hdst
        · simpa [singleCopyStateGraph, h] using hsrc
      have hlen : (singleCopyStateGraph G).len idx = G.w e := by simp [singleCopyStateGraph, h, e]
      ⟨Multigraph.Walk.cons e hst p, fun leW ⟨h1, h2⟩ f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · rwa [← hlen]
        · exact hpall leW h2 f hf'⟩

/-- In `singleCopyStateGraph G`, `StateDirSCC` at any downward-closed threshold `leW` with `leW 0`
is equivalent to `leW (b_T T x y)` for an MST `T`! -/
theorem singleCopy_scc_iff_b_T (T : SpanningTree G.toMultigraph) (hmst : T.IsMST)
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (x y : Fin G.n) :
    StateDirSCC (singleCopyStateGraph G) (fun i => leW ((singleCopyStateGraph G).len i)) x y ↔
      leW (b_T T x y) := by
  constructor
  · rintro ⟨⟨q, hq⟩, _⟩
    obtain ⟨p, hp⟩ := projectSingleCopyWalk G q
    have hmax : leW p.maxEdge := by
      by_cases hnil : p.edgeList = []
      · have h0 : p.maxEdge = 0 := by
          cases p with
          | nil _ => rfl
          | cons _ _ _ => simp [Multigraph.Walk.edgeList] at hnil
        rw [h0]; exact hle0
      · obtain ⟨e, he, hwe⟩ := walk_exists_edge_eq_maxEdge p hnil
        rw [hwe]; exact hp leW hq e he
    exact hdown (mst_bottleneck_le hmst p) hmax
  · intro hbt
    have hreach : ∀ a b : Fin G.n, leW (b_T T a b) →
        StateDirReach (singleCopyStateGraph G) (fun i => leW ((singleCopyStateGraph G).len i)) a b := by
      intro a b hab
      obtain ⟨q, _, hqall⟩ := liftWalkToSingleCopy G (treePath T a b)
      refine ⟨q, hqall leW fun e he => hdown (walk_w_le_maxEdge_of_mem_edgeList (treePath T a b) he) hab⟩
    exact ⟨hreach x y hbt, hreach y x (by rwa [b_T_comm])⟩

/-- Exact MST merge hierarchy (`c0 = 2`) on `singleCopyStateGraph G` via `buildLaminarHierarchyWithRoot`. -/
noncomputable def exactMSTHierarchyWithRoot (T : SpanningTree G.toMultigraph) (hmst : T.IsMST) :
    { H : OrderedHierarchy (singleCopyStateGraph G) //
      H.c0 = 2 ∧ ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r } := by
  classical
  let Wset : Finset ℝ := T.edges.image G.w
  let compLe : ℝ → Fin G.n → Finset (Fin G.n) := fun w x =>
    Finset.univ.filter fun y => b_T T x y ≤ w
  let compLt : ℝ → Fin G.n → Finset (Fin G.n) := fun w x =>
    Finset.univ.filter fun y => b_T T x y < w
  let leafCl : Finset (Finset (Fin G.n)) := Finset.univ.image fun x : Fin G.n => ({x} : Finset (Fin G.n))
  let mergeCl : Finset (Finset (Fin G.n)) :=
    Wset.biUnion fun w =>
      (Finset.univ.image (compLe w)).filter fun C =>
        ∃ x ∈ C, ∃ y ∈ C, b_T T x y = w
  let clusters : Finset (Finset (Fin G.n)) := leafCl ∪ mergeCl
  have hcomp_eq_of_mem : ∀ w x y, y ∈ compLe w x → compLe w y = compLe w x := by
    intro w x y hy
    have hxy : b_T T x y ≤ w := (Finset.mem_filter.mp hy).2
    ext z
    simp only [compLe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hyz; exact (b_T_triangle T x y z).trans (max_le hxy hyz)
    · intro hxz; exact (b_T_triangle T y x z).trans (max_le (by rwa [b_T_comm]) hxz)
  have hmerge_spec : ∀ C ∈ mergeCl,
      ∃ w ∈ Wset, (∀ x ∈ C, compLe w x = C) ∧ (∃ x ∈ C, ∃ y ∈ C, b_T T x y = w) := by
    intro C hC
    simp only [mergeCl, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hC
    obtain ⟨w, hw, ⟨x0, rfl⟩, hex⟩ := hC
    exact ⟨w, hw, fun x hx => hcomp_eq_of_mem w x0 x hx, hex⟩
  have hmerge_w_unique : ∀ {C : Finset (Fin G.n)} {w1 w2 : ℝ},
      (∀ x ∈ C, compLe w1 x = C) → (∃ x ∈ C, ∃ y ∈ C, b_T T x y = w1) →
      (∀ x ∈ C, compLe w2 x = C) → (∃ x ∈ C, ∃ y ∈ C, b_T T x y = w2) →
      w1 = w2 := by
    intro C w1 w2 h1 e1 h2 e2
    obtain ⟨x1, hx1, y1, hy1, hbt1⟩ := e1
    obtain ⟨x2, hx2, y2, hy2, hbt2⟩ := e2
    have hle1 : w1 ≤ w2 := by
      rw [← h2 x1 hx1] at hy1; have := (Finset.mem_filter.mp hy1).2; linarith
    have hle2 : w2 ≤ w1 := by
      rw [← h1 x2 hx2] at hy2; have := (Finset.mem_filter.mp hy2).2; linarith
    linarith
  have hW_pos : ∀ w ∈ Wset, 0 < w := by
    intro w hw; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hw; exact G.w_pos e
  let heightFn : Finset (Fin G.n) → ℝ := fun C =>
    if h : C ∈ mergeCl then (hmerge_spec C h).choose else 0
  have hheight_eq : ∀ {C : Finset (Fin G.n)} (hC : C ∈ mergeCl) {w : ℝ},
      (∀ x ∈ C, compLe w x = C) → (∃ x ∈ C, ∃ y ∈ C, b_T T x y = w) → heightFn C = w := by
    intro C hC w h1 e1
    dsimp only [heightFn]; rw [dif_pos hC]
    have hsp := (hmerge_spec C hC).choose_spec
    exact hmerge_w_unique hsp.2.1 hsp.2.2 h1 e1
  have hmem_merge_of_card2 : ∀ C ∈ clusters, 2 ≤ C.card → C ∈ mergeCl := by
    intro C hC h2
    rcases Finset.mem_union.mp hC with hl | hm
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hl; simp at h2
    · exact hm
  have hcompLt_mem : ∀ (W : ℝ) (x : Fin G.n), 0 < W → compLt W x ∈ clusters := by
    intro W x hW
    by_cases h1 : (compLt W x).card ≤ 1
    · have hx : x ∈ compLt W x := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [b_T_self]; exact hW⟩
      have heq : compLt W x = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => by
        by_contra hne
        have h2 := Finset.one_lt_card.mpr ⟨x, hx, y, hy, Ne.symm hne⟩; omega⟩
      rw [heq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    · have h2 : 1 < (compLt W x).card := by omega
      obtain ⟨a0, ha0, b0, hb0, hab0⟩ := Finset.one_lt_card.mp h2
      let pairs := (compLt W x) ×ˢ (compLt W x)
      have hpne : pairs.Nonempty := ⟨(a0, b0), Finset.mem_product.mpr ⟨ha0, hb0⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ := pairs.exists_max_image (fun p => b_T T p.1 p.2) hpne
      set w := b_T T a b
      have hw_pos : 0 < w := by
        have hne_list : (treePath T a0 b0).edgeList ≠ [] := by
          cases h : treePath T a0 b0 with
          | nil _ => exact absurd rfl hab0
          | cons _ _ _ => simp [Multigraph.Walk.edgeList]
        obtain ⟨e0, he0, hwe0⟩ := walk_exists_edge_eq_maxEdge (treePath T a0 b0) hne_list
        have h0le : b_T T a0 b0 ≤ w := hab_max (a0, b0) (Finset.mem_product.mpr ⟨ha0, hb0⟩)
        have hpos0 : 0 < b_T T a0 b0 := by
          change 0 < (treePath T a0 b0).maxEdge; rw [hwe0]; exact G.w_pos e0
        linarith
      have hab_ne : a ≠ b := by
        intro he; have : b_T T a b = 0 := by rw [he, b_T_self]
        linarith
      have hw_in_Wset : w ∈ Wset := by
        have hne_list : (treePath T a b).edgeList ≠ [] := by
          cases h : treePath T a b with
          | nil _ => exact absurd rfl hab_ne
          | cons _ _ _ => simp [Multigraph.Walk.edgeList]
        obtain ⟨e, he, hwe⟩ := walk_exists_edge_eq_maxEdge (treePath T a b) hne_list
        have heT : e ∈ T.edges := (walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T a b) e he
        exact Finset.mem_image.mpr ⟨e, heT, hwe.symm⟩
      have ha_lt : b_T T x a < W := (Finset.mem_filter.mp (Finset.mem_product.mp hab_mem).1).2
      have hb_lt : b_T T x b < W := (Finset.mem_filter.mp (Finset.mem_product.mp hab_mem).2).2
      have hw_lt : w < W := by
        calc w = b_T T a b := rfl
          _ ≤ max (b_T T a x) (b_T T x b) := b_T_triangle T a x b
          _ = max (b_T T x a) (b_T T x b) := by rw [b_T_comm T a x]
          _ < W := max_lt ha_lt hb_lt
      have heq : compLt W x = compLe w x := by
        ext z
        simp only [compLt, compLe, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hz
          have hx_in : x ∈ compLt W x := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [b_T_self]; exact hW⟩
          have hz_in : z ∈ compLt W x := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
          exact hab_max (x, z) (Finset.mem_product.mpr ⟨hx_in, hz_in⟩)
        · intro hz; exact lt_of_le_of_lt hz hw_lt
      refine Finset.mem_union_right _ ?_
      simp only [mergeCl, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨w, hw_in_Wset, ⟨x, heq.symm⟩, a, (Finset.mem_product.mp hab_mem).1,
        b, (Finset.mem_product.mp hab_mem).2, rfl⟩
  refine buildLaminarHierarchyWithRoot (D := singleCopyStateGraph G) (c0 := 2)
    { c0_ge_one := by norm_num
      clusters := clusters
      nonempty_mem := ?_
      singleton_mem := fun x => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
      laminar := ?_
      height := heightFn
      height_pos := ?_
      height_mono := ?_
      subclusters_lt_scc := ?_
      cluster_conn_scc := ?_
      roots_global_scc := ?_ }
  · intro C hC
    rcases Finset.mem_union.mp hC with hl | hm
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hl; exact Finset.singleton_nonempty x
    · obtain ⟨_, _, _, x, hx, _⟩ := hmerge_spec C hm; exact ⟨x, hx⟩
  · intro A hA B hB
    rcases Finset.mem_union.mp hA with hlA | hmA
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hlA
      by_cases hx : x ∈ B
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hx))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr hx)
    · rcases Finset.mem_union.mp hB with hlB | hmB
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hlB
        by_cases hy : y ∈ A
        · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hy))
        · exact Or.inl (Finset.disjoint_singleton_right.mpr hy)
      · by_cases hdisj : Disjoint A B
        · exact Or.inl hdisj
        · rw [Finset.not_disjoint_iff] at hdisj
          obtain ⟨z, hzA, hzB⟩ := hdisj
          obtain ⟨wA, _, hAeq, _⟩ := hmerge_spec A hmA
          obtain ⟨wB, _, hBeq, _⟩ := hmerge_spec B hmB
          rw [← hAeq z hzA, ← hBeq z hzB]
          rcases le_total wA wB with hle | hle
          · right; left; intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hle⟩
          · right; right; intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hle⟩
  · intro C hC h2
    have hm := hmem_merge_of_card2 C hC h2
    dsimp only [heightFn]; rw [dif_pos hm]
    exact hW_pos _ (hmerge_spec C hm).choose_spec.1
  · intro A hA B hB h2A hAB
    have hmA := hmem_merge_of_card2 A hA h2A
    have hltAB : A.card < B.card := Finset.card_lt_card hAB
    have hmB := hmem_merge_of_card2 B hB (le_trans h2A (le_of_lt hltAB))
    obtain ⟨wA, _, hAeq, x, hxA, y, hyA, hbtA⟩ := hmerge_spec A hmA
    obtain ⟨wB, _, hBeq, xB, hxB, yB, hyB, hbtB⟩ := hmerge_spec B hmB
    rw [hheight_eq hmA hAeq ⟨x, hxA, y, hyA, hbtA⟩, hheight_eq hmB hBeq ⟨xB, hxB, yB, hyB, hbtB⟩]
    have hxB' : x ∈ B := hAB.1 hxA
    have hyB' : y ∈ B := hAB.1 hyA
    rw [← hBeq x hxB'] at hyB'
    have := (Finset.mem_filter.mp hyB').2
    linarith
  · intro C hC h2 x hx y hy
    change Fin G.n at x y
    have hm := hmem_merge_of_card2 C hC h2
    obtain ⟨w, hw, hCeq, a, ha, b, hb, hbt⟩ := hmerge_spec C hm
    have hh : heightFn C = w := hheight_eq hm hCeq ⟨a, ha, b, hb, hbt⟩
    rw [hh]
    have hscc_iff := singleCopy_scc_iff_b_T G T hmst (leW := (· < w)) (hW_pos w hw) (fun h1 h2 => lt_of_le_of_lt h1 h2) x y
    rw [hscc_iff]
    constructor
    · rintro ⟨M, hM, hMC, hxM, hyM⟩
      by_cases hM2 : 2 ≤ M.card
      · have hmM := hmem_merge_of_card2 M hM hM2
        obtain ⟨wM, _, hMeq, _, _, _, _, _⟩ := hmerge_spec M hmM
        have hwM_lt : wM < w := by
          by_contra hge; push Not at hge
          have hsub : C ⊆ M := by
            rw [← hCeq x hx, ← hMeq x hxM]
            intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hge⟩
          exact (Finset.ssubset_iff_subset_ne.mp hMC).2 (Finset.Subset.antisymm hMC.1 hsub)
        rw [← hMeq x hxM] at hyM
        exact lt_of_le_of_lt (Finset.mem_filter.mp hyM).2 hwM_lt
      · have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨x, hxM⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : M.card = 1)
        have hxy : x = y := by
          rw [hz] at hxM hyM
          exact (Finset.mem_singleton.mp hxM).trans (Finset.mem_singleton.mp hyM).symm
        rw [hxy, b_T_self]; exact hW_pos w hw
    · intro hlt
      refine ⟨compLt w x, hcompLt_mem w x (hW_pos w hw), ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [b_T_self]; exact hW_pos w hw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        rw [← hCeq x hx]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_of_lt (Finset.mem_filter.mp hz).2⟩
      · intro heq
        have ha' : a ∈ compLt w x := heq ▸ ha
        have hb' : b ∈ compLt w x := heq ▸ hb
        have hax : b_T T x a < w := (Finset.mem_filter.mp ha').2
        have hbx : b_T T x b < w := (Finset.mem_filter.mp hb').2
        have h1 : b_T T a b ≤ max (b_T T a x) (b_T T x b) := b_T_triangle T a x b
        rw [b_T_comm T a x] at h1
        have := max_lt hax hbx
        linarith
  · intro C hC h2
    have hm := hmem_merge_of_card2 C hC h2
    obtain ⟨w, hw, hCeq, a, ha, b, hb, hbt⟩ := hmerge_spec C hm
    have hh : heightFn C = w := hheight_eq hm hCeq ⟨a, ha, b, hb, hbt⟩
    rw [hh]
    refine ⟨fun i => (singleCopyStateGraph G).len i ≤ w, fun i hi => by linarith [hW_pos w hw], ?_⟩
    intro x hx y
    change Fin G.n at x y
    have hscc_iff := singleCopy_scc_iff_b_T G T hmst (leW := (· ≤ w)) (le_of_lt (hW_pos w hw)) (fun h1 h2 => le_trans h1 h2) x y
    rw [hscc_iff, ← hCeq x hx]
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩⟩
  · intro x y
    change Fin G.n at x y
    constructor
    · intro _
      refine ⟨?_, ?_⟩
      · obtain ⟨p⟩ := G.connected x y
        obtain ⟨q, _, hq⟩ := liftWalkToSingleCopy G p
        exact ⟨q, hq (fun _ => True) (fun _ _ => trivial)⟩
      · obtain ⟨p⟩ := G.connected y x
        obtain ⟨q, _, hq⟩ := liftWalkToSingleCopy G p
        exact ⟨q, hq (fun _ => True) (fun _ _ => trivial)⟩
    · intro _
      by_cases h1 : G.n ≤ 1
      · have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
        subst hxy
        exact ⟨{x}, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩),
          Finset.mem_singleton_self x, Finset.mem_singleton_self x⟩
      · have hWne : Wset.Nonempty := by
          obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp (by rw [Finset.card_fin]; omega : 1 < (Finset.univ : Finset (Fin G.n)).card)
          have hne_l : (treePath T u v).edgeList ≠ [] := by
            cases h : treePath T u v with | nil _ => exact absurd rfl huv | cons _ _ _ => simp [Multigraph.Walk.edgeList]
          obtain ⟨e, he, _⟩ := walk_exists_edge_eq_maxEdge (treePath T u v) hne_l
          exact ⟨G.w e, Finset.mem_image.mpr ⟨e, (walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T u v) e he, rfl⟩⟩
        obtain ⟨wmax, hwmax, hmax⟩ := Wset.exists_max_image id hWne
        obtain ⟨eStar, heStarT, heStarW⟩ := Finset.mem_image.mp hwmax
        have hall : compLe wmax x = Finset.univ := by
          ext z; simp only [compLe, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases hxz : x = z
          · subst hxz; rw [b_T_self]; exact le_of_lt (hW_pos wmax hwmax)
          · have hne_l : (treePath T x z).edgeList ≠ [] := by
              cases h : treePath T x z with | nil _ => exact absurd rfl hxz | cons _ _ _ => simp [Multigraph.Walk.edgeList]
            obtain ⟨e, he, hwe⟩ := walk_exists_edge_eq_maxEdge (treePath T x z) hne_l
            have heT : e ∈ T.edges := (walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T x z) e he
            change (treePath T x z).maxEdge ≤ wmax
            rw [hwe]
            exact hmax (G.w e) (Finset.mem_image.mpr ⟨e, heT, rfl⟩)
        have huniv_mem : (Finset.univ : Finset (Fin G.n)) ∈ mergeCl := by
          simp only [mergeCl, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨wmax, hwmax, ⟨x, hall⟩, G.u eStar, G.v eStar, ?_⟩
          rw [b_T_of_edge T heStarT (Or.inl ⟨rfl, rfl⟩), heStarW]
        exact ⟨Finset.univ, Finset.mem_union_right _ huniv_mem, Finset.mem_univ x, Finset.mem_univ y⟩

/-- Small-branch construction (`N ≤ 2 * (L N)^4`) in `Comp`, running in `O(m + N)` ops. -/
noncomputable def constructLocalSmall : Comp (LocalHierarchyResult G) :=
  (buildMST G.toMultigraph G.connected G.n_pos).bindWith fun T hT =>
    Comp.bind (Comp.emitN .realCompare (4 * G.n * L G.n) ()) fun _ =>
      Comp.bind (Comp.emitN .arrayWrite (8 * G.m + 8 * G.n) ()) fun _ =>
        let hr := exactMSTHierarchyWithRoot G T (hT ▸ buildMST_isMST G.toMultigraph G.connected G.n_pos)
        Comp.pure
          { D := singleCopyStateGraph G
            N_le := by change G.n ≤ 4 * G.n; omega
            copies_per_vertex_le := fun v => by
              have hle1 : (Finset.univ.filter fun x : Fin (singleCopyStateGraph G).N =>
                  (singleCopyStateGraph G).proj x = v).card ≤ 1 :=
                Finset.card_le_one.mpr fun a ha b hb =>
                  (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
              omega
            M_le := by change 2 * G.m ≤ 8 * G.m + 2 * G.n; omega
            H := hr.val
            c0_eq := hr.property.1
            isAnc_root := hr.property.2
            nativeEntry := id
            nativeEntry_proj := fun _ => rfl
            geodesic_realized := fun s t p _ =>
              let ⟨q, hqlen, _⟩ := liftWalkToSingleCopy G p
              ⟨t, rfl, q, hqlen⟩ }

theorem constructLocalSmall_cost_le (hsmall : G.n ≤ 2 * (L G.n) ^ 4) :
    ((constructLocalSmall G).cost : ℝ) ≤ 30000 * ((G.m : ℝ) + (G.n : ℝ)) := by
  have hN_le : G.n ≤ 2 ^ 1024 := bounded_L4_le G.n hsmall
  have hpow2 : 2 ^ 1025 = 2 ^ 1024 + 2 ^ 1024 := by
    rw [show (1025 : ℕ) = 1024 + 1 by norm_num, pow_succ]; omega
  have hL_le : L G.n ≤ 1025 := by
    unfold L
    apply Nat.clog_le_of_le_pow
    have h1 : 2 ≤ 2 ^ 1024 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 1024 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have htau_le : tau G.n ≤ 6 := by
    unfold tau
    have hN16 : (G.n : ℝ) + 16 ≤ (2 : ℝ) ^ (1025 : ℕ) := by
      have h16 : 16 ≤ 2 ^ 1024 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ 1024 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      have hnat : G.n + 16 ≤ 2 ^ 1025 := by omega
      exact_mod_cast hnat
    have h1 : Real.logb 2 ((G.n : ℝ) + 16) ≤ 1025 := by
      calc Real.logb 2 ((G.n : ℝ) + 16)
          ≤ Real.logb 2 ((2 : ℝ) ^ (1025 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by have : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _; linarith) hN16
        _ = 1025 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    have hpos1 : 0 < Real.logb 2 ((G.n : ℝ) + 16) := by linarith [logb_two_ge_four G.n]
    have h2 : Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16)) ≤ 11 := by
      calc Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16))
          ≤ Real.logb 2 ((2 : ℝ) ^ (11 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos1 (by linarith [show (2 : ℝ) ^ (11 : ℕ) = 2048 by norm_num])
        _ = 11 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    have hpos2 : 0 < Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16)) := by linarith [logb_logb_two_ge_two G.n]
    have h3 : Real.logb 2 (Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16))) ≤ 4 := by
      calc Real.logb 2 (Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16)))
          ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos2 (by linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num])
        _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    linarith
  have hmst := buildMST_cost G.toMultigraph G.connected G.n_pos
  unfold constructLocalSmall
  simp only [Comp.bindWith_cost, Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  push_cast
  have hL_R : (L G.n : ℝ) ≤ 1025 := by exact_mod_cast hL_le
  have hn0 : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  clear hN_le hpow2 hL_le hsmall
  nlinarith

end SmallBranch

end SSSP.Local
