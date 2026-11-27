import SSSP.Primitives.MSTLimits
import SSSP.Primitives.KnownFibonacciHeap
import SSSP.Primitives.KnownInitializableArray
import SSSP.Primitives.StoredContractionComponents
import SSSP.Primitives.StoredContractionEdges

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

/-! ## Section 2: Spanning Trees, Canonical MST, Cut Property, and Bottleneck Property -/

section SpanningTrees

variable {G : Multigraph}

/-- Edge comparison key `(G.w e, e.val)` for strict total ordering of edges. -/
def edgeKey (G : Multigraph) (e : Fin G.m) : EdgeKey := ⟨G.w e, e.val⟩

theorem edgeKey_injective (G : Multigraph) : Function.Injective (edgeKey G) := by
  intro e₁ e₂ h
  have hidx : e₁.val = e₂.val := congrArg EdgeKey.idx h
  exact Fin.ext hidx

/-- Strict total order on edges comparing `(G.w e, e.val)`. -/
def edgeLt (G : Multigraph) (e₁ e₂ : Fin G.m) : Prop := edgeKey G e₁ < edgeKey G e₂

/-- Predicate that a walk uses only edges from a subset `E : Finset (Fin G.m)`. -/
def WalkUsesOnly (E : Finset (Fin G.m)) : ∀ {x y : Fin G.n}, G.Walk x y → Prop
  | _, _, .nil _ => True
  | _, _, .cons e _ rest => e ∈ E ∧ WalkUsesOnly E rest

theorem walkUsesOnly_iff_mem_edgeList (E : Finset (Fin G.m)) :
    ∀ {x y : Fin G.n} (p : G.Walk x y), WalkUsesOnly E p ↔ ∀ e ∈ p.edgeList, e ∈ E
  | _, _, .nil _ => by simp [WalkUsesOnly, Multigraph.Walk.edgeList]
  | _, _, .cons e _ rest => by
    simp [WalkUsesOnly, Multigraph.Walk.edgeList, walkUsesOnly_iff_mem_edgeList E rest]

theorem walkUsesOnly_mono {E₁ E₂ : Finset (Fin G.m)} (hsub : E₁ ⊆ E₂)
    {x y : Fin G.n} {p : G.Walk x y} (hp : WalkUsesOnly E₁ p) : WalkUsesOnly E₂ p :=
  (walkUsesOnly_iff_mem_edgeList E₂ p).mpr fun e he => hsub ((walkUsesOnly_iff_mem_edgeList E₁ p).mp hp e he)

theorem walkUsesOnly_append {E : Finset (Fin G.m)} :
    ∀ {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z),
      WalkUsesOnly E (p.append q) ↔ WalkUsesOnly E p ∧ WalkUsesOnly E q
  | _, _, _, .nil _, _ => by simp [Multigraph.Walk.append, WalkUsesOnly]
  | _, _, _, .cons _ _ rest, q => by
    simp [Multigraph.Walk.append, WalkUsesOnly, walkUsesOnly_append rest q, and_assoc]

theorem walkUsesOnly_reverse {E : Finset (Fin G.m)} :
    ∀ {x y : Fin G.n} (p : G.Walk x y), WalkUsesOnly E p.reverse ↔ WalkUsesOnly E p
  | _, _, .nil _ => by simp [Multigraph.Walk.reverse, WalkUsesOnly]
  | _, _, .cons e _ rest => by
    simp [Multigraph.Walk.reverse, walkUsesOnly_append, WalkUsesOnly, walkUsesOnly_reverse rest, and_comm]

theorem walkUsesOnly_suffixFrom {E : Finset (Fin G.m)} :
    ∀ {x y : Fin G.n} (p : G.Walk x y) (z : Fin G.n) (hz : z ∈ p.support),
      WalkUsesOnly E p → WalkUsesOnly E (p.suffixFrom z hz)
  | _, _, .nil _, z, hz, _ => by
    simp only [Multigraph.Walk.support, List.mem_singleton] at hz; subst hz; trivial
  | x, _, .cons e h rest, z, hz, hp => by
    obtain ⟨he, hrest⟩ := hp
    unfold Multigraph.Walk.suffixFrom
    split_ifs with hzx
    · subst hzx; exact ⟨he, hrest⟩
    · exact walkUsesOnly_suffixFrom rest z _ hrest

theorem walkUsesOnly_toPath {E : Finset (Fin G.m)} :
    ∀ {x y : Fin G.n} (p : G.Walk x y), WalkUsesOnly E p → WalkUsesOnly E p.toPath.1
  | _, _, .nil _, _ => trivial
  | x, _, .cons e h rest, hp => by
    obtain ⟨he, hrest⟩ := hp
    unfold Multigraph.Walk.toPath
    have ih := walkUsesOnly_toPath rest hrest
    rcases htp : rest.toPath with ⟨q, hnodup, hlen, hedges⟩
    rw [htp] at ih
    dsimp only at ih ⊢
    split_ifs with hx
    · exact walkUsesOnly_suffixFrom q x hx ih
    · exact ⟨he, ih⟩

theorem walk_maxEdge_append :
    ∀ {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z),
      (p.append q).maxEdge = max p.maxEdge q.maxEdge
  | _, _, _, .nil _, q => by
    simp [Multigraph.Walk.append, Multigraph.Walk.maxEdge, max_eq_right q.maxEdge_nonneg]
  | _, _, _, .cons e _ rest, q => by
    simp [Multigraph.Walk.append, Multigraph.Walk.maxEdge, walk_maxEdge_append rest q, max_assoc]

theorem walk_maxEdge_reverse :
    ∀ {x y : Fin G.n} (p : G.Walk x y), p.reverse.maxEdge = p.maxEdge
  | _, _, .nil _ => rfl
  | _, _, .cons e _ rest => by
    simp [Multigraph.Walk.reverse, walk_maxEdge_append, Multigraph.Walk.maxEdge,
      max_eq_left (G.w_nonneg e), walk_maxEdge_reverse rest, max_comm]

theorem walk_maxEdge_suffixFrom_le :
    ∀ {x y : Fin G.n} (p : G.Walk x y) (z : Fin G.n) (hz : z ∈ p.support),
      (p.suffixFrom z hz).maxEdge ≤ p.maxEdge
  | _, _, .nil _, z, hz => by
    simp only [Multigraph.Walk.support, List.mem_singleton] at hz; subst hz; exact le_refl 0
  | x, _, .cons e h rest, z, hz => by
    unfold Multigraph.Walk.suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · exact le_trans (walk_maxEdge_suffixFrom_le rest z _) (le_max_right _ _)

theorem walk_maxEdge_toPath_le :
    ∀ {x y : Fin G.n} (p : G.Walk x y), p.toPath.1.maxEdge ≤ p.maxEdge
  | _, _, .nil _ => le_refl 0
  | x, _, .cons e h rest => by
    unfold Multigraph.Walk.toPath
    have ih := walk_maxEdge_toPath_le rest
    rcases htp : rest.toPath with ⟨q, hnodup, hlen, hedges⟩
    rw [htp] at ih
    dsimp only at ih ⊢
    split_ifs with hx
    · exact le_trans (walk_maxEdge_suffixFrom_le q x hx)
        (le_trans ih (le_max_right _ _))
    · exact max_le_max_left (G.w e) ih

theorem walk_w_le_maxEdge_of_mem_edgeList :
    ∀ {x y : Fin G.n} (p : G.Walk x y) {e : Fin G.m}, e ∈ p.edgeList → G.w e ≤ p.maxEdge
  | _, _, .nil _, _, h => by simp [Multigraph.Walk.edgeList] at h
  | _, _, .cons e' _ rest, e, h => by
    simp only [Multigraph.Walk.edgeList, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (walk_w_le_maxEdge_of_mem_edgeList rest h) (le_max_right _ _)

theorem walk_exists_edge_eq_maxEdge :
    ∀ {x y : Fin G.n} (p : G.Walk x y),
      p.edgeList ≠ [] → ∃ e ∈ p.edgeList, p.maxEdge = G.w e
  | _, _, .nil _, h => absurd rfl h
  | _, _, .cons e _ rest, _ => by
    cases rest with
    | nil _ =>
      refine ⟨e, by simp [Multigraph.Walk.edgeList], ?_⟩
      simp [Multigraph.Walk.maxEdge, max_eq_left (G.w_nonneg e)]
    | cons e' h' rest' =>
      obtain ⟨f, hf, hmax⟩ := walk_exists_edge_eq_maxEdge (.cons e' h' rest') (by simp [Multigraph.Walk.edgeList])
      by_cases hle : G.w e ≤ (Multigraph.Walk.cons e' h' rest').maxEdge
      · refine ⟨f, List.mem_cons_of_mem _ hf, ?_⟩
        change max (G.w e) (Multigraph.Walk.cons e' h' rest').maxEdge = G.w f
        rw [max_eq_right hle, hmax]
      · refine ⟨e, List.mem_cons_self, ?_⟩
        change max (G.w e) (Multigraph.Walk.cons e' h' rest').maxEdge = G.w e
        rw [max_eq_left (le_of_not_ge hle)]

/-- An edge `e` crosses a vertex cut `S : Finset (Fin G.n)`. -/
def CrossesCut (G : Multigraph) (S : Finset (Fin G.n)) (e : Fin G.m) : Prop :=
  (G.u e ∈ S ∧ G.v e ∉ S) ∨ (G.u e ∉ S ∧ G.v e ∈ S)

theorem crossesCut_of_edgeStep {S : Finset (Fin G.n)} {x y : Fin G.n} {e : Fin G.m}
    (hstep : G.EdgeStep x y e) (hdiff : (x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)) :
    CrossesCut G S e := by
  rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hdiff
  · rcases hdiff with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx⟩

/-- Any walk from inside `S` to outside `S` (or vice versa) contains an edge crossing `S`. -/
theorem walk_exists_cut_edge (S : Finset (Fin G.n)) :
    ∀ {x y : Fin G.n} (p : G.Walk x y),
      ((x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)) →
      ∃ e ∈ p.edgeList, CrossesCut G S e
  | _, _, .nil _, h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact absurd h1 h2; exact absurd h2 h1
  | x, z, .cons e hstep rest, hdiff => by
    rename_i y
    by_cases hxy : (x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)
    · exact ⟨e, List.mem_cons_self, crossesCut_of_edgeStep hstep hxy⟩
    · have hyz : (y ∈ S ∧ z ∉ S) ∨ (y ∉ S ∧ z ∈ S) := by
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> tauto
      obtain ⟨f, hf, hcross⟩ := walk_exists_cut_edge S rest hyz
      exact ⟨f, List.mem_cons_of_mem _ hf, hcross⟩

/-! ### Reachability in an Edge Subset and Component Counting -/

/-- Reachability between `x` and `y` using only edges in `E`. -/
def ReachableIn (G : Multigraph) (E : Finset (Fin G.m)) (x y : Fin G.n) : Prop :=
  ∃ p : G.Walk x y, WalkUsesOnly E p

theorem reachableIn_refl (E : Finset (Fin G.m)) (x : Fin G.n) : ReachableIn G E x x :=
  ⟨.nil x, trivial⟩

theorem reachableIn_symm {E : Finset (Fin G.m)} {x y : Fin G.n} (h : ReachableIn G E x y) :
    ReachableIn G E y x :=
  let ⟨p, hp⟩ := h; ⟨p.reverse, (walkUsesOnly_reverse p).mpr hp⟩

theorem reachableIn_trans {E : Finset (Fin G.m)} {x y z : Fin G.n}
    (h1 : ReachableIn G E x y) (h2 : ReachableIn G E y z) : ReachableIn G E x z :=
  let ⟨p, hp⟩ := h1; let ⟨q, hq⟩ := h2; ⟨p.append q, (walkUsesOnly_append p q).mpr ⟨hp, hq⟩⟩

theorem reachableIn_mono {E₁ E₂ : Finset (Fin G.m)} (hsub : E₁ ⊆ E₂) {x y : Fin G.n}
    (h : ReachableIn G E₁ x y) : ReachableIn G E₂ x y :=
  let ⟨p, hp⟩ := h; ⟨p, walkUsesOnly_mono hsub hp⟩

theorem reachableIn_of_edge {E : Finset (Fin G.m)} {x y : Fin G.n} {e : Fin G.m}
    (he : e ∈ E) (hstep : G.EdgeStep x y e) : ReachableIn G E x y :=
  ⟨.cons e hstep (.nil y), ⟨he, trivial⟩⟩

theorem reachableIn_univ_iff (x y : Fin G.n) :
    ReachableIn G Finset.univ x y ↔ G.Reachable x y := by
  constructor
  · rintro ⟨p, _⟩; exact ⟨p⟩
  · rintro ⟨p⟩; exact ⟨p, (walkUsesOnly_iff_mem_edgeList _ p).mpr fun e _ => Finset.mem_univ e⟩

theorem reachableIn_empty_iff (x y : Fin G.n) : ReachableIn G ∅ x y ↔ x = y := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil _ => rfl
    | cons e _ _ => exact absurd hp.1 (Finset.notMem_empty e)
  · rintro rfl; exact reachableIn_refl ∅ x

/-- Equivalence relation of connected components in `(Fin G.n, E)`. -/
def reachableSetoid (G : Multigraph) (E : Finset (Fin G.m)) : Setoid (Fin G.n) where
  r := ReachableIn G E
  iseqv := ⟨reachableIn_refl E, reachableIn_symm, reachableIn_trans⟩

/-- Number of connected components of `(Fin G.n, E)`. -/
noncomputable def numComponents (G : Multigraph) (E : Finset (Fin G.m)) : ℕ := by
  classical
  exact Fintype.card (Quotient (reachableSetoid G E))

theorem numComponents_empty (G : Multigraph) : numComponents G ∅ = G.n := by
  classical
  unfold numComponents
  have heq : Quotient (reachableSetoid G ∅) ≃ Fin G.n :=
    { toFun := Quotient.lift id (fun a b h => (reachableIn_empty_iff a b).mp h)
      invFun := Quotient.mk (reachableSetoid G ∅)
      left_inv := by
        intro q; refine Quotient.inductionOn q fun x => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

theorem reachableIn_insert_iff (E : Finset (Fin G.m)) (e : Fin G.m) (x y : Fin G.n) :
    ReachableIn G (insert e E) x y ↔
      ReachableIn G E x y ∨
      (ReachableIn G E x (G.u e) ∧ ReachableIn G E (G.v e) y) ∨
      (ReachableIn G E x (G.v e) ∧ ReachableIn G E (G.u e) y) := by
  constructor
  · rintro ⟨p, hp⟩
    induction p with
    | nil a => exact Or.inl (reachableIn_refl E a)
    | cons e' hstep rest ih =>
      rename_i a b c
      obtain ⟨he', hrest⟩ := hp
      rcases Finset.mem_insert.mp he' with rfl | heE
      · rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih hrest with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
          · exact Or.inr (Or.inl ⟨reachableIn_refl E _, hbc⟩)
          · exact Or.inr (Or.inl ⟨reachableIn_refl E _, hvc⟩)
          · exact Or.inl huc
        · rcases ih hrest with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
          · exact Or.inr (Or.inr ⟨reachableIn_refl E _, hbc⟩)
          · exact Or.inl hvc
          · exact Or.inr (Or.inr ⟨reachableIn_refl E _, huc⟩)
      · have hab : ReachableIn G E a b := reachableIn_of_edge heE hstep
        rcases ih hrest with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
        · exact Or.inl (reachableIn_trans hab hbc)
        · exact Or.inr (Or.inl ⟨reachableIn_trans hab hbu, hvc⟩)
        · exact Or.inr (Or.inr ⟨reachableIn_trans hab hbv, huc⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reachableIn_mono (Finset.subset_insert e E) h
    · exact reachableIn_trans
        (reachableIn_mono (Finset.subset_insert e E) h1)
        (reachableIn_trans (reachableIn_of_edge (Finset.mem_insert_self e E) (Or.inl ⟨rfl, rfl⟩))
          (reachableIn_mono (Finset.subset_insert e E) h2))
    · exact reachableIn_trans
        (reachableIn_mono (Finset.subset_insert e E) h1)
        (reachableIn_trans (reachableIn_of_edge (Finset.mem_insert_self e E) (Or.inr ⟨rfl, rfl⟩))
          (reachableIn_mono (Finset.subset_insert e E) h2))

theorem numComponents_insert_of_reachable (E : Finset (Fin G.m)) {e : Fin G.m}
    (hreach : ReachableIn G E (G.u e) (G.v e)) :
    numComponents G (insert e E) = numComponents G E := by
  classical
  have hiff : ∀ x y, ReachableIn G (insert e E) x y ↔ ReachableIn G E x y := by
    intro x y
    rw [reachableIn_insert_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact reachableIn_trans h1 (reachableIn_trans hreach h2)
      · exact reachableIn_trans h1 (reachableIn_trans (reachableIn_symm hreach) h2)
    · exact Or.inl
  unfold numComponents
  have heq : Quotient (reachableSetoid G (insert e E)) ≃ Quotient (reachableSetoid G E) :=
    { toFun := Quotient.lift (Quotient.mk (reachableSetoid G E)) (fun a b h =>
        Quotient.sound ((hiff a b).mp h))
      invFun := Quotient.lift (Quotient.mk (reachableSetoid G (insert e E))) (fun a b h =>
        Quotient.sound ((hiff a b).mpr h))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  exact Fintype.card_congr heq

theorem numComponents_insert_of_not_reachable (E : Finset (Fin G.m)) {e : Fin G.m}
    (hnot : ¬ ReachableIn G E (G.u e) (G.v e)) :
    numComponents G (insert e E) + 1 = numComponents G E := by
  classical
  let sE := reachableSetoid G E
  let sI := reachableSetoid G (insert e E)
  let qu : Quotient sE := Quotient.mk sE (G.u e)
  let qv : Quotient sE := Quotient.mk sE (G.v e)
  have hne : qu ≠ qv := fun h => hnot (Quotient.exact h)
  let collapse : Quotient sE → { q : Quotient sE // q ≠ qv } := fun q =>
    if h : q = qv then ⟨qu, hne⟩ else ⟨q, h⟩
  have hcompat : ∀ a b : Fin G.n, ReachableIn G (insert e E) a b →
      collapse (Quotient.mk sE a) = collapse (Quotient.mk sE b) := by
    intro a b hab
    rw [reachableIn_insert_iff] at hab
    rcases hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : Quotient.mk sE a = Quotient.mk sE b := Quotient.sound h
      rw [this]
    · have ha : Quotient.mk sE a = qu := Quotient.sound h1
      have hb : Quotient.mk sE b = qv := Quotient.sound (reachableIn_symm h2)
      simp [collapse, ha, hb, hne]
    · have ha : Quotient.mk sE a = qv := Quotient.sound h1
      have hb : Quotient.mk sE b = qu := Quotient.sound (reachableIn_symm h2)
      simp [collapse, ha, hb, hne]
  have hmono : ∀ a b : Fin G.n, sE.r a b → Quotient.mk sI a = Quotient.mk sI b :=
    fun _ _ h => Quotient.sound (reachableIn_mono (Finset.subset_insert e E) h)
  have heq : Quotient sI ≃ { q : Quotient sE // q ≠ qv } :=
    { toFun := Quotient.lift (fun a => collapse (Quotient.mk sE a)) hcompat
      invFun := fun q => Quotient.lift (Quotient.mk sI) hmono q.1
      left_inv := by
        intro x
        refine Quotient.inductionOn x fun a => ?_
        change Quotient.lift (Quotient.mk sI) hmono (collapse (Quotient.mk sE a)).1 = Quotient.mk sI a
        dsimp only [collapse]
        split_ifs with h
        · have hav : ReachableIn G E a (G.v e) := Quotient.exact h
          change Quotient.mk sI (G.u e) = Quotient.mk sI a
          apply Quotient.sound
          exact (reachableIn_insert_iff E e (G.u e) a).mpr
            (Or.inr (Or.inl ⟨reachableIn_refl E _, reachableIn_symm hav⟩))
        · rfl
      right_inv := by
        rintro ⟨q, hq⟩
        refine Quotient.inductionOn q (fun a ha => ?_) hq
        ext; simp [collapse, ha] }
  unfold numComponents
  change Fintype.card (Quotient sI) + 1 = Fintype.card (Quotient sE)
  rw [Fintype.card_congr heq]
  have hcompl := Fintype.card_subtype_compl (fun q : Quotient sE => q = qv)
  have huniq : Fintype.card { q : Quotient sE // q = qv } = 1 := Fintype.card_subtype_eq qv
  have hpos : 1 ≤ Fintype.card (Quotient sE) := by
    have : Nonempty (Quotient sE) := ⟨qu⟩
    exact Fintype.card_pos
  change Fintype.card { q : Quotient sE // ¬(q = qv) } + 1 = Fintype.card (Quotient sE)
  omega

theorem numComponents_add_card_ge (G : Multigraph) (E : Finset (Fin G.m)) :
    G.n ≤ numComponents G E + E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => rw [numComponents_empty, Finset.card_empty, add_zero]
  | insert e s hns ih =>
    rw [Finset.card_insert_of_notMem hns]
    by_cases hr : ReachableIn G s (G.u e) (G.v e)
    · rw [numComponents_insert_of_reachable s hr]; omega
    · have h := numComponents_insert_of_not_reachable s hr; omega

/-- `E` is acyclic (a forest): every edge in `E` is a bridge. -/
def IsForest (G : Multigraph) (E : Finset (Fin G.m)) : Prop :=
  ∀ e ∈ E, ¬ ReachableIn G (E.erase e) (G.u e) (G.v e)

theorem isForest_iff_numComponents_add_card (G : Multigraph) (E : Finset (Fin G.m)) :
    IsForest G E ↔ numComponents G E + E.card = G.n := by
  classical
  constructor
  · intro hf
    induction E using Finset.induction_on with
    | empty => rw [numComponents_empty, Finset.card_empty, add_zero]
    | insert e s hns ih =>
      have hne : ¬ ReachableIn G s (G.u e) (G.v e) := by
        have h1 := hf e (Finset.mem_insert_self e s)
        simpa [Finset.erase_insert hns] using h1
      have hfs : IsForest G s := fun f hfs' hr =>
        hf f (Finset.mem_insert_of_mem hfs')
          (reachableIn_mono (Finset.erase_subset_erase f (Finset.subset_insert e s)) hr)
      have h1 := ih hfs
      have h2 := numComponents_insert_of_not_reachable s hne
      rw [Finset.card_insert_of_notMem hns]; omega
  · intro heq e he hreach
    have hins : insert e (E.erase e) = E := Finset.insert_erase he
    have h1 := numComponents_insert_of_reachable (E.erase e) hreach
    rw [hins] at h1
    have hge := numComponents_add_card_ge G (E.erase e)
    have hcard : (E.erase e).card + 1 = E.card := Finset.card_erase_add_one he
    omega

theorem numComponents_eq_one_iff (G : Multigraph) (hn : 1 ≤ G.n) (E : Finset (Fin G.m)) :
    numComponents G E = 1 ↔ ∀ x y : Fin G.n, ReachableIn G E x y := by
  classical
  unfold numComponents
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩ x y
    have hx := hc (Quotient.mk (reachableSetoid G E) x)
    have hy := hc (Quotient.mk (reachableSetoid G E) y)
    exact Quotient.exact (hx.trans hy.symm)
  · intro hconn
    let x0 : Fin G.n := ⟨0, hn⟩
    refine ⟨Quotient.mk (reachableSetoid G E) x0, fun q => Quotient.inductionOn q fun y => ?_⟩
    exact Quotient.sound (hconn y x0)

/-! ### Spanning Trees, Unique Tree Paths, `D_T`, and Bottlenecks `b_T` -/

/-- A spanning tree of `G`: a connected acyclic subset of edges of `G`. -/
structure SpanningTree (G : Multigraph) where
  edges : Finset (Fin G.m)
  connected : ∀ x y : Fin G.n, ReachableIn G edges x y
  acyclic : IsForest G edges

namespace SpanningTree

theorem card_edges (T : SpanningTree G) (hn : 1 ≤ G.n) : T.edges.card + 1 = G.n := by
  have h1 := (isForest_iff_numComponents_add_card G T.edges).mp T.acyclic
  have h2 := (numComponents_eq_one_iff G hn T.edges).mpr T.connected
  omega

theorem no_loop (T : SpanningTree G) {e : Fin G.m} (he : e ∈ T.edges) : G.u e ≠ G.v e := by
  intro heq
  apply T.acyclic e he
  rw [heq]
  exact reachableIn_refl _ _

/-- Any connected edge set of cardinality `G.n - 1` is automatically a spanning tree. -/
def ofConnectedCard (E : Finset (Fin G.m)) (hn : 1 ≤ G.n)
    (hconn : ∀ x y : Fin G.n, ReachableIn G E x y) (hcard : E.card + 1 = G.n) :
    SpanningTree G where
  edges := E
  connected := hconn
  acyclic := by
    rw [isForest_iff_numComponents_add_card]
    have h1 := (numComponents_eq_one_iff G hn E).mpr hconn
    omega

/-- Total edge weight of a spanning tree. -/
def totalWeight (T : SpanningTree G) : ℝ := ∑ e ∈ T.edges, G.w e

/-- `T` is a minimum spanning tree of `G`. -/
def IsMST (T : SpanningTree G) : Prop :=
  ∀ T' : SpanningTree G, T.totalWeight ≤ T'.totalWeight

private theorem mem_support_of_mem_edgeList :
    ∀ {x y : Fin G.n} (p : G.Walk x y) {e : Fin G.m},
      e ∈ p.edgeList → G.u e ∈ p.support ∧ G.v e ∈ p.support
  | _, _, .nil _, _, h => by simp [Multigraph.Walk.edgeList] at h
  | x, _, .cons e' hstep rest, e, h => by
    simp only [Multigraph.Walk.edgeList, List.mem_cons] at h
    rcases h with rfl | h
    · rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ rest.head_mem_support⟩
      · exact ⟨List.mem_cons_of_mem _ rest.head_mem_support, List.mem_cons_self⟩
    · obtain ⟨hu, hv⟩ := mem_support_of_mem_edgeList rest h
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

/-- In a spanning tree, simple paths between any two vertices are unique. -/
theorem simple_path_unique (T : SpanningTree G) :
    ∀ {x y : Fin G.n} (p q : G.Walk x y),
      p.support.Nodup → q.support.Nodup →
      WalkUsesOnly T.edges p → WalkUsesOnly T.edges q → p = q
  | x, _, .nil _, .nil _, _, _, _, _ => rfl
  | x, _, .nil _, .cons _ _ rest, _, hqn, _, _ => by
    exfalso
    have hx := (List.nodup_cons.mp hqn).1
    exact hx rest.last_mem_support
  | x, _, .cons _ _ rest, .nil _, hpn, _, _, _ => by
    exfalso
    have hx := (List.nodup_cons.mp hpn).1
    exact hx rest.last_mem_support
  | x, z, .cons e₁ h₁ p', .cons e₂ h₂ q', hpn, hqn, hp, hq => by
    obtain ⟨he₁, hp'⟩ := hp
    obtain ⟨he₂, hq'⟩ := hq
    rename_i y₁ y₂
    have hxn_p : x ∉ p'.support := (List.nodup_cons.mp hpn).1
    have hxn_q : x ∉ q'.support := (List.nodup_cons.mp hqn).1
    have he₁_not_p' : e₁ ∉ p'.edgeList := fun hm => by
      obtain ⟨hu, hv⟩ := mem_support_of_mem_edgeList p' hm
      rcases h₁ with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hxn_p hu
      · exact hxn_p hv
    have he₁_not_q' : e₁ ∉ q'.edgeList := fun hm => by
      obtain ⟨hu, hv⟩ := mem_support_of_mem_edgeList q' hm
      rcases h₁ with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hxn_q hu
      · exact hxn_q hv
    have heq_e : e₁ = e₂ := by
      by_contra hne
      have hq_no_e₁ : WalkUsesOnly (T.edges.erase e₁) (.cons e₂ h₂ q') := by
        rw [walkUsesOnly_iff_mem_edgeList]
        intro f hf
        have hfT : f ∈ T.edges := (walkUsesOnly_iff_mem_edgeList T.edges (.cons e₂ h₂ q')).mp ⟨he₂, hq'⟩ f hf
        refine Finset.mem_erase.mpr ⟨?_, hfT⟩
        rintro rfl
        simp only [Multigraph.Walk.edgeList, List.mem_cons] at hf
        rcases hf with h12 | hf'
        · exact hne h12
        · exact he₁_not_q' hf'
      have hp'_no_e₁ : WalkUsesOnly (T.edges.erase e₁) p' := by
        rw [walkUsesOnly_iff_mem_edgeList]
        intro f hf
        have hfT : f ∈ T.edges := (walkUsesOnly_iff_mem_edgeList T.edges p').mp hp' f hf
        exact Finset.mem_erase.mpr ⟨fun hfe => he₁_not_p' (hfe ▸ hf), hfT⟩
      have hxy₁ : ReachableIn G (T.edges.erase e₁) x y₁ :=
        reachableIn_trans ⟨.cons e₂ h₂ q', hq_no_e₁⟩ (reachableIn_symm ⟨p', hp'_no_e₁⟩)
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact T.acyclic e₁ he₁ hxy₁
      · exact T.acyclic e₁ he₁ (reachableIn_symm hxy₁)
    subst heq_e
    have hnl : G.u e₁ ≠ G.v e₁ := T.no_loop he₁
    have hy : y₁ = y₂ := by
      rcases h₁ with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ <;> rcases h₂ with ⟨h2u, h2v⟩ | ⟨h2u, h2v⟩
      · rw [← h1v, h2v]
      · exact absurd (h1u.trans h2v.symm) hnl
      · exact absurd (h2u.trans h1v.symm) hnl
      · rw [← h1u, h2u]
    subst hy
    have hrest : p' = q' :=
      simple_path_unique T p' q' (List.nodup_cons.mp hpn).2 (List.nodup_cons.mp hqn).2 hp' hq'
    subst hrest; rfl

end SpanningTree

/-- The unique simple tree path in `T` from `x` to `y`. -/
noncomputable def treePath (T : SpanningTree G) (x y : Fin G.n) : G.Walk x y :=
  ((T.connected x y).choose.toPath).1

theorem treePath_nodup (T : SpanningTree G) (x y : Fin G.n) :
    (treePath T x y).support.Nodup :=
  ((T.connected x y).choose.toPath).2.1

theorem treePath_usesOnly (T : SpanningTree G) (x y : Fin G.n) :
    WalkUsesOnly T.edges (treePath T x y) :=
  walkUsesOnly_toPath _ (T.connected x y).choose_spec

theorem treePath_unique (T : SpanningTree G) {x y : Fin G.n} (p : G.Walk x y)
    (hn : p.support.Nodup) (hu : WalkUsesOnly T.edges p) :
    p = treePath T x y :=
  T.simple_path_unique p (treePath T x y) hn (treePath_nodup T x y) hu (treePath_usesOnly T x y)

theorem treePath_self (T : SpanningTree G) (x : Fin G.n) :
    treePath T x x = .nil x :=
  (treePath_unique T (.nil x) (List.nodup_singleton x) trivial).symm

/-- Tree path length `D_T(x, y)`. -/
noncomputable def D_T (T : SpanningTree G) (x y : Fin G.n) : ℝ :=
  (treePath T x y).len

/-- Tree bottleneck `b_T(x, y) = max_{e ∈ T[x, y]} w(e)`. -/
noncomputable def b_T (T : SpanningTree G) (x y : Fin G.n) : ℝ :=
  (treePath T x y).maxEdge

theorem D_T_self (T : SpanningTree G) (x : Fin G.n) : D_T T x x = 0 := by
  simp [D_T, treePath_self, Multigraph.Walk.len]

theorem b_T_self (T : SpanningTree G) (x : Fin G.n) : b_T T x x = 0 := by
  simp [b_T, treePath_self, Multigraph.Walk.maxEdge]

theorem D_T_nonneg (T : SpanningTree G) (x y : Fin G.n) : 0 ≤ D_T T x y :=
  (treePath T x y).len_nonneg

theorem b_T_nonneg (T : SpanningTree G) (x y : Fin G.n) : 0 ≤ b_T T x y :=
  (treePath T x y).maxEdge_nonneg

theorem b_T_le_D_T (T : SpanningTree G) (x y : Fin G.n) : b_T T x y ≤ D_T T x y :=
  (treePath T x y).maxEdge_le_len

private theorem walk_support_reverse :
    ∀ {x y : Fin G.n} (p : G.Walk x y), p.reverse.support = p.support.reverse
  | _, _, .nil _ => rfl
  | x, _, .cons e h rest => by
    rename_i z y
    have happ : ∀ {a b c : Fin G.n} (p₁ : G.Walk a b) (p₂ : G.Walk b c),
        (p₁.append p₂).support = p₁.support.dropLast ++ p₂.support := by
      intro a b c p₁ p₂
      induction p₁ with
      | nil _ => simp [Multigraph.Walk.append, Multigraph.Walk.support]
      | cons _ _ r ih =>
        simp only [Multigraph.Walk.append, Multigraph.Walk.support]
        have hne : r.support ≠ [] := by cases r <;> simp [Multigraph.Walk.support]
        rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih]
    simp only [Multigraph.Walk.reverse, Multigraph.Walk.support, happ,
      walk_support_reverse rest, List.reverse_cons]
    have hy : rest.support.reverse.dropLast ++ [y, x] = rest.support.reverse ++ [x] := by
      have hhead : rest.support = y :: rest.support.tail := by
        cases rest <;> rfl
      conv_lhs => rw [hhead, List.reverse_cons, List.dropLast_concat]
      conv_rhs => rw [hhead, List.reverse_cons]
      simp
    exact hy

theorem treePath_reverse (T : SpanningTree G) (x y : Fin G.n) :
    (treePath T x y).reverse = treePath T y x := by
  apply treePath_unique T
  · rw [walk_support_reverse, List.nodup_reverse]; exact treePath_nodup T x y
  · exact (walkUsesOnly_reverse _).mpr (treePath_usesOnly T x y)

theorem D_T_comm (T : SpanningTree G) (x y : Fin G.n) : D_T T x y = D_T T y x := by
  unfold D_T
  rw [← treePath_reverse T x y, Multigraph.Walk.len_reverse]

theorem b_T_comm (T : SpanningTree G) (x y : Fin G.n) : b_T T x y = b_T T y x := by
  unfold b_T
  rw [← treePath_reverse T x y, walk_maxEdge_reverse]

theorem b_T_triangle (T : SpanningTree G) (x y z : Fin G.n) :
    b_T T x z ≤ max (b_T T x y) (b_T T y z) := by
  let w := (treePath T x y).append (treePath T y z)
  have hw_u : WalkUsesOnly T.edges w :=
    (walkUsesOnly_append _ _).mpr ⟨treePath_usesOnly T x y, treePath_usesOnly T y z⟩
  have hpath : w.toPath.1 = treePath T x z :=
    treePath_unique T w.toPath.1 w.toPath.2.1 (walkUsesOnly_toPath w hw_u)
  calc b_T T x z = w.toPath.1.maxEdge := by rw [hpath]; rfl
    _ ≤ w.maxEdge := walk_maxEdge_toPath_le w
    _ = max (b_T T x y) (b_T T y z) := walk_maxEdge_append (treePath T x y) (treePath T y z)

/-! ### Fundamental Cut Exchange and Bottleneck Property (Lemma 3.5) -/

/-- Fundamental cut induced by deleting an edge `e` from spanning tree `T`. -/
noncomputable def fundamentalCut (T : SpanningTree G) (e : Fin G.m) : Finset (Fin G.n) := by
  classical
  exact Finset.univ.filter fun z => ReachableIn G (T.edges.erase e) (G.u e) z

theorem mem_fundamentalCut_iff (T : SpanningTree G) (e : Fin G.m) (z : Fin G.n) :
    z ∈ fundamentalCut T e ↔ ReachableIn G (T.edges.erase e) (G.u e) z := by
  classical
  simp [fundamentalCut]

theorem u_mem_fundamentalCut (T : SpanningTree G) (e : Fin G.m) :
    G.u e ∈ fundamentalCut T e :=
  (mem_fundamentalCut_iff T e (G.u e)).mpr (reachableIn_refl _ _)

theorem v_notMem_fundamentalCut (T : SpanningTree G) {e : Fin G.m} (he : e ∈ T.edges) :
    G.v e ∉ fundamentalCut T e := by
  rw [mem_fundamentalCut_iff]; exact T.acyclic e he

theorem not_crossesCut_of_mem_erase (T : SpanningTree G) {e f : Fin G.m}
    (hf : f ∈ T.edges.erase e) : ¬ CrossesCut G (fundamentalCut T e) f := by
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · rw [mem_fundamentalCut_iff] at hu hv
    exact hv (reachableIn_trans hu (reachableIn_of_edge hf (Or.inl ⟨rfl, rfl⟩)))
  · rw [mem_fundamentalCut_iff] at hu hv
    exact hu (reachableIn_trans hv (reachableIn_of_edge hf (Or.inr ⟨rfl, rfl⟩)))

/-- Deleting `e ∈ T.edges` splits `T` into exactly two components: `fundamentalCut T e`
and its complement (the component of `G.v e`). -/
theorem reachableIn_erase_of_notMem_fundamentalCut (T : SpanningTree G) {e : Fin G.m}
    (he : e ∈ T.edges) {z : Fin G.n} (hz : z ∉ fundamentalCut T e) :
    ReachableIn G (T.edges.erase e) (G.v e) z := by
  have hconn : ReachableIn G (insert e (T.edges.erase e)) (G.u e) z := by
    rw [Finset.insert_erase he]; exact T.connected (G.u e) z
  rw [reachableIn_insert_iff] at hconn
  rcases hconn with hu | ⟨_, hvz⟩ | ⟨huv, _⟩
  · exact absurd ((mem_fundamentalCut_iff T e z).mpr hu) hz
  · exact hvz
  · exact absurd huv (T.acyclic e he)

/-- Exchanging `e ∈ T.edges` with any edge `f` crossing `fundamentalCut T e` produces
a new spanning tree of `G`. -/
def SpanningTree.exchangeCut (T : SpanningTree G) (hn : 1 ≤ G.n)
    {e f : Fin G.m} (he : e ∈ T.edges) (hcross : CrossesCut G (fundamentalCut T e) f) :
    SpanningTree G := by
  classical
  refine SpanningTree.ofConnectedCard (insert f (T.edges.erase e)) hn ?_ ?_
  · intro x y
    have hfv : ReachableIn G (insert f (T.edges.erase e)) (G.u e) (G.v e) := by
      rcases hcross with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
      · have h1 : ReachableIn G (T.edges.erase e) (G.u e) (G.u f) :=
          (mem_fundamentalCut_iff T e _).mp hfu
        have h2 : ReachableIn G (T.edges.erase e) (G.v e) (G.v f) :=
          reachableIn_erase_of_notMem_fundamentalCut T he hfv
        exact reachableIn_trans (reachableIn_mono (Finset.subset_insert _ _) h1)
          (reachableIn_trans (reachableIn_of_edge (Finset.mem_insert_self _ _) (Or.inl ⟨rfl, rfl⟩))
            (reachableIn_mono (Finset.subset_insert _ _) (reachableIn_symm h2)))
      · have h1 : ReachableIn G (T.edges.erase e) (G.u e) (G.v f) :=
          (mem_fundamentalCut_iff T e _).mp hfv
        have h2 : ReachableIn G (T.edges.erase e) (G.v e) (G.u f) :=
          reachableIn_erase_of_notMem_fundamentalCut T he hfu
        exact reachableIn_trans (reachableIn_mono (Finset.subset_insert _ _) h1)
          (reachableIn_trans (reachableIn_of_edge (Finset.mem_insert_self _ _) (Or.inr ⟨rfl, rfl⟩))
            (reachableIn_mono (Finset.subset_insert _ _) (reachableIn_symm h2)))
    have hxy : ReachableIn G (insert e (T.edges.erase e)) x y := by
      rw [Finset.insert_erase he]; exact T.connected x y
    rw [reachableIn_insert_iff] at hxy
    rcases hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact reachableIn_mono (Finset.subset_insert _ _) h
    · exact reachableIn_trans (reachableIn_mono (Finset.subset_insert _ _) h1)
        (reachableIn_trans hfv (reachableIn_mono (Finset.subset_insert _ _) h2))
    · exact reachableIn_trans (reachableIn_mono (Finset.subset_insert _ _) h1)
        (reachableIn_trans (reachableIn_symm hfv) (reachableIn_mono (Finset.subset_insert _ _) h2))
  · have hfn : f ∉ T.edges.erase e := fun hmem => not_crossesCut_of_mem_erase T hmem hcross
    rw [Finset.card_insert_of_notMem hfn]
    have h1 := Finset.card_erase_add_one he
    have h2 := T.card_edges hn
    omega

/-- If an edge `e` lies on the unique tree path `treePath T x y`, then deleting `e`
separates `x` and `y` across `fundamentalCut T e`. -/
theorem treePath_edge_separates (T : SpanningTree G) {x y : Fin G.n} {e : Fin G.m}
    (he : e ∈ (treePath T x y).edgeList) :
    (x ∈ fundamentalCut T e ∧ y ∉ fundamentalCut T e) ∨
    (x ∉ fundamentalCut T e ∧ y ∈ fundamentalCut T e) := by
  have hsplit : ∀ {a b : Fin G.n} (p : G.Walk a b),
      p.support.Nodup → WalkUsesOnly T.edges p → e ∈ p.edgeList →
      (a ∈ fundamentalCut T e ∧ b ∉ fundamentalCut T e) ∨
      (a ∉ fundamentalCut T e ∧ b ∈ fundamentalCut T e) := by
    intro a b p
    induction p with
    | nil _ => intro _ _ hm; simp [Multigraph.Walk.edgeList] at hm
    | cons e' hstep rest ih =>
      rename_i a₀ b₀ c₀
      intro hpn ⟨he'T, hrestT⟩ hm
      have hxn : a₀ ∉ rest.support := (List.nodup_cons.mp hpn).1
      have hrn : rest.support.Nodup := (List.nodup_cons.mp hpn).2
      simp only [Multigraph.Walk.edgeList, List.mem_cons] at hm
      rcases hm with rfl | hm
      · have he_not_rest : e ∉ rest.edgeList := fun hmr => by
          obtain ⟨hu, hv⟩ := SpanningTree.mem_support_of_mem_edgeList rest hmr
          rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hxn hu
          · exact hxn hv
        have hrest_er : ReachableIn G (T.edges.erase e) b₀ c₀ :=
          ⟨rest, (walkUsesOnly_iff_mem_edgeList _ rest).mpr fun f hf =>
            Finset.mem_erase.mpr ⟨fun hfe => he_not_rest (hfe ▸ hf),
              (walkUsesOnly_iff_mem_edgeList _ rest).mp hrestT f hf⟩⟩
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Or.inl ⟨u_mem_fundamentalCut T e, fun hc => ?_⟩
          rw [mem_fundamentalCut_iff] at hc
          exact T.acyclic e he'T (reachableIn_trans hc (reachableIn_symm hrest_er))
        · refine Or.inr ⟨v_notMem_fundamentalCut T he'T, ?_⟩
          rw [mem_fundamentalCut_iff]
          exact hrest_er
      · have he_ne : e' ≠ e := by
          rintro rfl
          obtain ⟨hu, hv⟩ := SpanningTree.mem_support_of_mem_edgeList rest hm
          rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hxn hu
          · exact hxn hv
        have hab : ReachableIn G (T.edges.erase e) a₀ b₀ :=
          reachableIn_of_edge (Finset.mem_erase.mpr ⟨he_ne, he'T⟩) hstep
        have heq_mem : a₀ ∈ fundamentalCut T e ↔ b₀ ∈ fundamentalCut T e := by
          simp only [mem_fundamentalCut_iff]
          exact ⟨fun h => reachableIn_trans h hab, fun h => reachableIn_trans h (reachableIn_symm hab)⟩
        rcases ih hrn hrestT hm with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · exact Or.inl ⟨heq_mem.mpr hb, hc⟩
        · exact Or.inr ⟨fun ha => hb (heq_mem.mp ha), hc⟩
  exact hsplit (treePath T x y) (treePath_nodup T x y) (treePath_usesOnly T x y) he

/-- **Bottleneck Property (Lemma 3.5)**:
In any minimum spanning tree `T` of `G`, the tree bottleneck `b_T T x y` is at most
the maximum edge weight of any `x`--`y` walk `p` in `G`. -/
theorem mst_bottleneck_le {T : SpanningTree G} (hmst : T.IsMST) {x y : Fin G.n}
    (p : G.Walk x y) : b_T T x y ≤ p.maxEdge := by
  classical
  have hn : 1 ≤ G.n := by have := x.isLt; omega
  by_cases hempty : (treePath T x y).edgeList = []
  · cases htp : treePath T x y with
    | nil _ => unfold b_T; rw [htp]; exact p.maxEdge_nonneg
    | cons _ _ _ => simp [Multigraph.Walk.edgeList, htp] at hempty
  · obtain ⟨e, he_path, hmax⟩ := walk_exists_edge_eq_maxEdge (treePath T x y) hempty
    have heT : e ∈ T.edges := (walkUsesOnly_iff_mem_edgeList T.edges _).mp (treePath_usesOnly T x y) e he_path
    have hsep := treePath_edge_separates T he_path
    obtain ⟨f, hf_p, hcross⟩ := walk_exists_cut_edge (fundamentalCut T e) p hsep
    have hwf_le : G.w f ≤ p.maxEdge := walk_w_le_maxEdge_of_mem_edgeList p hf_p
    have hwe_le_wf : G.w e ≤ G.w f := by
      let T' := T.exchangeCut hn heT hcross
      have hmin := hmst T'
      have hfn : f ∉ T.edges.erase e := fun hm => not_crossesCut_of_mem_erase T hm hcross
      have hsumT' : T'.totalWeight = (∑ g ∈ T.edges.erase e, G.w g) + G.w f := by
        simp only [T', SpanningTree.exchangeCut, SpanningTree.ofConnectedCard,
          SpanningTree.totalWeight, Finset.sum_insert hfn]
        ring
      have hsumT : T.totalWeight = (∑ g ∈ T.edges.erase e, G.w g) + G.w e := by
        simp only [SpanningTree.totalWeight]
        rw [← Finset.add_sum_erase _ _ heT]; ring
      linarith
    unfold b_T; rw [hmax]; exact le_trans hwe_le_wf hwf_le

/-- Particular case of Lemma 3.5: for every edge `e` connecting `x` and `y`,
`b_T T x y ≤ G.w e` in any minimum spanning tree `T`. -/
theorem mst_bottleneck_le_edge {T : SpanningTree G} (hmst : T.IsMST)
    {x y : Fin G.n} {e : Fin G.m} (hstep : G.EdgeStep x y e) :
    b_T T x y ≤ G.w e := by
  have h := mst_bottleneck_le hmst (.cons e hstep (.nil y))
  simpa [Multigraph.Walk.maxEdge, max_eq_left (G.w_nonneg e)] using h

/-! ### Existence of Spanning Trees, Canonical MST, and the Cut Property (Lemma 3.4) -/

/-- Every connected multigraph with `G.n ≥ 1` has a spanning tree. -/
theorem exists_spanningTree (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) : Nonempty (SpanningTree G) := by
  classical
  let connSets : Finset (Finset (Fin G.m)) :=
    Finset.univ.filter fun E => ∀ x y : Fin G.n, ReachableIn G E x y
  have huniv : (Finset.univ : Finset (Fin G.m)) ∈ connSets :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x y => (reachableIn_univ_iff x y).mpr (hconn x y)⟩
  obtain ⟨E, hE, hmin⟩ := connSets.exists_min_image Finset.card ⟨Finset.univ, huniv⟩
  have hEconn : ∀ x y, ReachableIn G E x y := (Finset.mem_filter.mp hE).2
  refine ⟨⟨E, hEconn, ?_⟩⟩
  intro e he hreach
  have hEr_conn : ∀ x y, ReachableIn G (E.erase e) x y := by
    intro x y
    have hxy : ReachableIn G (insert e (E.erase e)) x y := by
      rw [Finset.insert_erase he]; exact hEconn x y
    rw [reachableIn_insert_iff] at hxy
    rcases hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact reachableIn_trans h1 (reachableIn_trans hreach h2)
    · exact reachableIn_trans h1 (reachableIn_trans (reachableIn_symm hreach) h2)
  have hEr_mem : E.erase e ∈ connSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEr_conn⟩
  have hle := hmin (E.erase e) hEr_mem
  have hlt : (E.erase e).card < E.card := Finset.card_erase_lt_of_mem he
  omega

/-- Index sum tie-breaker used to select the canonical minimum spanning tree. -/
def indexSum (E : Finset (Fin G.m)) : ℕ := ∑ e ∈ E, e.val

/-- The canonical minimum spanning tree of a connected multigraph `G` (`1 ≤ G.n`):
minimizes total real edge weight first, and among all minimum-weight spanning trees
minimizes `indexSum` (equivalently satisfies the strict `(G.w e, e.val)` cut property). -/
noncomputable def canonicalMST (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) : SpanningTree G := by
  classical
  let allTrees : Finset (Finset (Fin G.m)) :=
    Finset.univ.filter fun E => (∀ x y : Fin G.n, ReachableIn G E x y) ∧ IsForest G E
  have hne : allTrees.Nonempty := by
    obtain ⟨T0⟩ := exists_spanningTree G hconn hn
    exact ⟨T0.edges, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T0.connected, T0.acyclic⟩⟩
  let minW := (allTrees.exists_min_image (fun E => ∑ e ∈ E, G.w e) hne).choose
  let minWTrees : Finset (Finset (Fin G.m)) :=
    allTrees.filter fun E => (∑ e ∈ E, G.w e) = (∑ e ∈ minW, G.w e)
  have hne2 : minWTrees.Nonempty :=
    ⟨minW, Finset.mem_filter.mpr ⟨(allTrees.exists_min_image _ hne).choose_spec.1, rfl⟩⟩
  let bestE := (minWTrees.exists_min_image indexSum hne2).choose
  have hbest_mem : bestE ∈ allTrees :=
    (Finset.mem_filter.mp (minWTrees.exists_min_image indexSum hne2).choose_spec.1).1
  have hprops := (Finset.mem_filter.mp hbest_mem).2
  exact ⟨bestE, hprops.1, hprops.2⟩

theorem canonicalMST_spec (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) :
    (canonicalMST G hconn hn).IsMST ∧
    (∀ T' : SpanningTree G, T'.totalWeight = (canonicalMST G hconn hn).totalWeight →
      indexSum (canonicalMST G hconn hn).edges ≤ indexSum T'.edges) := by
  classical
  unfold canonicalMST
  set allTrees : Finset (Finset (Fin G.m)) :=
    Finset.univ.filter fun E => (∀ x y : Fin G.n, ReachableIn G E x y) ∧ IsForest G E
  have hne : allTrees.Nonempty := by
    obtain ⟨T0⟩ := exists_spanningTree G hconn hn
    exact ⟨T0.edges, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T0.connected, T0.acyclic⟩⟩
  set minW := (allTrees.exists_min_image (fun E => ∑ e ∈ E, G.w e) hne).choose
  have hminW_spec := (allTrees.exists_min_image (fun E => ∑ e ∈ E, G.w e) hne).choose_spec
  set minWTrees : Finset (Finset (Fin G.m)) :=
    allTrees.filter fun E => (∑ e ∈ E, G.w e) = (∑ e ∈ minW, G.w e)
  have hne2 : minWTrees.Nonempty :=
    ⟨minW, Finset.mem_filter.mpr ⟨hminW_spec.1, rfl⟩⟩
  set bestE := (minWTrees.exists_min_image indexSum hne2).choose
  have hbest_spec := (minWTrees.exists_min_image indexSum hne2).choose_spec
  have hbest_w : (∑ e ∈ bestE, G.w e) = (∑ e ∈ minW, G.w e) :=
    (Finset.mem_filter.mp hbest_spec.1).2
  constructor
  · intro T'
    have hT'_mem : T'.edges ∈ allTrees :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T'.connected, T'.acyclic⟩
    change (∑ e ∈ bestE, G.w e) ≤ ∑ e ∈ T'.edges, G.w e
    rw [hbest_w]
    exact hminW_spec.2 T'.edges hT'_mem
  · intro T' hw
    have hT'_mem : T'.edges ∈ minWTrees := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, T'.connected, T'.acyclic⟩, ?_⟩
      change T'.totalWeight = ∑ e ∈ minW, G.w e
      rw [hw]; exact hbest_w
    exact hbest_spec.2 T'.edges hT'_mem

theorem canonicalMST_isMST (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) : (canonicalMST G hconn hn).IsMST :=
  (canonicalMST_spec G hconn hn).1

/-- **Cut Property (Lemma 3.4)**: For any vertex cut `S`, its unique `(G.w e, e.val)`-least
crossing edge belongs to `canonicalMST G hconn hn`. -/
theorem canonicalMST_cut_property (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) (S : Finset (Fin G.n)) (e : Fin G.m)
    (hcross : CrossesCut G S e)
    (hleast : ∀ f : Fin G.m, CrossesCut G S f → edgeKey G e ≤ edgeKey G f) :
    e ∈ (canonicalMST G hconn hn).edges := by
  classical
  let T := canonicalMST G hconn hn
  by_contra hnot
  have hsep : (G.u e ∈ S ∧ G.v e ∉ S) ∨ (G.u e ∉ S ∧ G.v e ∈ S) := hcross
  obtain ⟨f, hf_path, hf_cross⟩ := walk_exists_cut_edge S (treePath T (G.u e) (G.v e)) hsep
  have hfT : f ∈ T.edges :=
    (walkUsesOnly_iff_mem_edgeList T.edges _).mp (treePath_usesOnly T (G.u e) (G.v e)) f hf_path
  have hef_ne : e ≠ f := fun h => hnot (h ▸ hfT)
  have hle : edgeKey G e ≤ edgeKey G f := hleast f hf_cross
  have hlt : edgeKey G e < edgeKey G f :=
    lt_of_le_of_ne hle (fun h => hef_ne (edgeKey_injective G h))
  -- Also `e` crosses `fundamentalCut T f` because `f` is on `treePath T (G.u e) (G.v e)`.
  have he_cross_f : CrossesCut G (fundamentalCut T f) e := treePath_edge_separates T hf_path
  let T' := T.exchangeCut hn hfT he_cross_f
  have hen : e ∉ T.edges.erase f := fun hm => hnot (Finset.mem_of_mem_erase hm)
  have hsumT' : T'.totalWeight = (∑ g ∈ T.edges.erase f, G.w g) + G.w e := by
    simp only [T', SpanningTree.exchangeCut, SpanningTree.ofConnectedCard,
      SpanningTree.totalWeight, Finset.sum_insert hen]
    ring
  have hsumT : T.totalWeight = (∑ g ∈ T.edges.erase f, G.w g) + G.w f := by
    simp only [SpanningTree.totalWeight]
    rw [← Finset.add_sum_erase _ _ hfT]; ring
  obtain ⟨hmst, hidx⟩ := canonicalMST_spec G hconn hn
  have hwm : T.totalWeight ≤ T'.totalWeight := hmst T'
  rcases hlt with hw_lt | ⟨hw_eq, hi_lt⟩
  · change G.w e < G.w f at hw_lt
    linarith
  · change G.w e = G.w f at hw_eq
    change e.val < f.val at hi_lt
    have hweq : T'.totalWeight = T.totalWeight := by linarith
    have him : indexSum T.edges ≤ indexSum T'.edges := hidx T' hweq
    have hidxT' : indexSum T'.edges = (∑ g ∈ T.edges.erase f, g.val) + e.val := by
      simp only [T', SpanningTree.exchangeCut, SpanningTree.ofConnectedCard,
        indexSum, Finset.sum_insert hen]
      omega
    have hidxT : indexSum T.edges = (∑ g ∈ T.edges.erase f, g.val) + f.val := by
      simp only [indexSum]
      rw [← Finset.add_sum_erase _ _ hfT]; omega
    omega

end SpanningTrees

/-! ## Section 3: Quotient Graphs and Bounded Prim Growth Pass (Algorithm 1 & Lemma 3.4) -/

section GrowthPass

/-- A connected quotient graph of `G` whose vertices are connected components of
an already-contracted edge set `contracted ⊆ canonicalMST`, and whose surviving
edges retain their original edge indices in `G`. -/
structure QuotientGraph (G : Multigraph) where
  H : Multigraph
  n_pos : 1 ≤ H.n
  connected : ∀ x y : Fin H.n, H.Reachable x y
  proj : Fin G.n → Fin H.n
  proj_surj : Function.Surjective proj
  origEdge : Fin H.m → Fin G.m
  origEdge_inj : Function.Injective origEdge
  w_eq : ∀ e : Fin H.m, H.w e = G.w (origEdge e)
  u_eq : ∀ e : Fin H.m, H.u e = proj (G.u (origEdge e))
  v_eq : ∀ e : Fin H.m, H.v e = proj (G.v (origEdge e))
  contracted : Finset (Fin G.m)
  proj_eq_iff : ∀ x y : Fin G.n, proj x = proj y ↔ ReachableIn G contracted x y
  complete : ∀ e : Fin G.m, proj (G.u e) ≠ proj (G.v e) → ∃ e' : Fin H.m, origEdge e' = e

namespace QuotientGraph

variable {G : Multigraph}

/-- Edge comparison key on a quotient graph using the retained original edge index. -/
def edgeKey (Q : QuotientGraph G) (e : Fin Q.H.m) : EdgeKey :=
  ⟨Q.H.w e, (Q.origEdge e).val⟩

theorem edgeKey_eq_orig (Q : QuotientGraph G) (e : Fin Q.H.m) :
    Q.edgeKey e = SSSP.Primitives.edgeKey G (Q.origEdge e) := by
  simp only [edgeKey, SSSP.Primitives.edgeKey, Q.w_eq]

/-- Initial quotient graph of `G` before any contractions (`H = G`, `contracted = ∅`). -/
def ofGraph (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) : QuotientGraph G where
  H := G
  n_pos := hn
  connected := hconn
  proj := id
  proj_surj := Function.surjective_id
  origEdge := id
  origEdge_inj := Function.injective_id
  w_eq := fun _ => rfl
  u_eq := fun _ => rfl
  v_eq := fun _ => rfl
  contracted := ∅
  proj_eq_iff := fun x y => (reachableIn_empty_iff x y).symm
  complete := fun e _ => ⟨e, rfl⟩

/-- Lifting a cut in `Q.H` to `G`: the minimum `Q.edgeKey`-edge crossing a cut `U`
in `Q.H` corresponds to an edge of `canonicalMST G hconn hn`. -/
theorem cut_lifts (Q : QuotientGraph G) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) (U : Finset (Fin Q.H.n)) (e : Fin Q.H.m)
    (hcross : CrossesCut Q.H U e)
    (hleast : ∀ f : Fin Q.H.m, CrossesCut Q.H U f → Q.edgeKey e ≤ Q.edgeKey f) :
    Q.origEdge e ∈ (canonicalMST G hconn hn).edges := by
  let S : Finset (Fin G.n) := Finset.univ.filter fun x => Q.proj x ∈ U
  have hmemS : ∀ x : Fin G.n, x ∈ S ↔ Q.proj x ∈ U := fun x => by simp [S]
  have hcrossG : CrossesCut G S (Q.origEdge e) := by
    unfold CrossesCut at hcross ⊢
    rw [hmemS, hmemS, ← Q.u_eq, ← Q.v_eq]
    exact hcross
  apply canonicalMST_cut_property G hconn hn S (Q.origEdge e) hcrossG
  intro g hg
  unfold CrossesCut at hg
  rw [hmemS, hmemS] at hg
  have hne : Q.proj (G.u g) ≠ Q.proj (G.v g) := by
    intro heq
    rw [heq] at hg
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  obtain ⟨f, rfl⟩ := Q.complete g hne
  have hf_cross : CrossesCut Q.H U f := by
    unfold CrossesCut
    rw [Q.u_eq, Q.v_eq]
    exact hg
  rw [← Q.edgeKey_eq_orig, ← Q.edgeKey_eq_orig]
  exact hleast f hf_cross


/-- Dense component IDs computed from the retained selected-edge stream. -/
private structure StoredMSTComponents (H : Multigraph) (edges : List (Fin H.m)) where
  size : ℕ
  part : Fin H.n → Fin size
  representative : Fin size → Fin H.n
  representative_part : ∀p,part (representative p)=p
  same_iff : ∀u v,part u=part v ↔ ReachableIn H edges.toFinset u v
  size_le : size≤H.n

private def mstFloodRelation (H : Multigraph) (edges : List (Fin H.m))
    (network : Fin H.n → List (Fin H.n))
    (correct : ∀u v,v∈network u ↔∃e∈edges,(H.u e=u ∧H.v e=v)∨(H.v e=u ∧H.u e=v))
    (bound : (∑u,(network u).length)≤2*edges.length) :
    FloodRelation ⟨H.n,2*edges.length,network,bound⟩ where
  related := ReachableIn H edges.toFinset
  refl := reachableIn_refl _
  symm := reachableIn_symm
  trans := reachableIn_trans
  arc :=by
    intro u v member
    obtain ⟨e,he,step⟩:=(correct u v).mp member
    apply reachableIn_of_edge (List.mem_toFinset.mpr he)
    rcases step with h|⟨h1,h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h2,h1⟩
  closed :=by
    intro labels closed u v c start path
    obtain ⟨walk,uses⟩:=path
    induction walk with
    | nil _=>exact start
    | cons e step rest ih=>
      apply ih _ uses.2
      apply closed _ _ start
      apply (correct _ _).mpr
      refine ⟨e,List.mem_toFinset.mp uses.1,?_⟩
      rcases step with h|⟨h1,h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h2,h1⟩

private noncomputable def buildStoredMSTComponents (H : Multigraph) (edges : List (Fin H.m)) :
    Comp (StoredMSTComponents H edges) :=by
  let network:=buildEndpointNeighbors H.u H.v edges
  have bound : (∑u,(network.val u).length)≤2*edges.length :=
    (buildEndpointNeighbors_total H.u H.v edges).le
  let graph : Digraph:=⟨H.n,2*edges.length,network.val,bound⟩
  let relation:=mstFloodRelation H edges network.val (buildEndpointNeighbors_mem H.u H.v edges) bound
  let dense:=buildStoredFloodPartition graph relation
  exact ⟨⟨dense.val.size,dense.val.part,dense.val.representative,
    dense.val.representative_part,dense.val.same_iff,dense.val.size_le⟩,network.trace++dense.trace⟩

private theorem buildStoredMSTComponents_cost (H : Multigraph) (edges : List (Fin H.m)) :
    (buildStoredMSTComponents H edges).cost≤28*H.n+12*edges.length :=by
  unfold buildStoredMSTComponents
  simp only [Comp.cost,List.length_append]
  change (buildEndpointNeighbors H.u H.v edges).cost+(buildStoredFloodPartition _ _).cost≤_
  have h:=buildStoredFloodPartition_cost
    (⟨H.n,2*edges.length,(buildEndpointNeighbors H.u H.v edges).val,
      (buildEndpointNeighbors_total H.u H.v edges).le⟩ : Digraph)
    (mstFloodRelation H edges _ (buildEndpointNeighbors_mem H.u H.v edges) _)
  rw [buildEndpointNeighbors_cost]
  change (buildStoredFloodPartition _ _).cost≤27*H.n+3*(2*edges.length) at h
  omega

private theorem StoredMSTComponents.size_eq (H : Multigraph) (edges : List (Fin H.m))
    (data : StoredMSTComponents H edges) : data.size=numComponents H edges.toFinset :=by
  classical
  let forward : Quotient (reachableSetoid H edges.toFinset)→Fin data.size :=
    Quotient.lift data.part (fun _ _ h=>(data.same_iff _ _).mpr h)
  let backward : Fin data.size→Quotient (reachableSetoid H edges.toFinset) :=
    fun p=>Quotient.mk _ (data.representative p)
  let equiv : Quotient (reachableSetoid H edges.toFinset) ≃ Fin data.size := {
    toFun:=forward
    invFun:=backward
    left_inv:=by
      intro q
      refine Quotient.inductionOn q ?_
      intro v
      apply Quotient.sound
      exact (data.same_iff _ _).mp (data.representative_part _)
    right_inv:=data.representative_part }
  have h:=Fintype.card_congr equiv
  simpa only [Fintype.card_fin,numComponents] using h.symm

/-- Legacy mathematical quotient, retained as a proof reference. Production growth
passes execute `contractFromEdges`, whose dense IDs and incidence rows are stored
by the component traversal and edge-copy algorithms. -/
noncomputable def contract (Q : QuotientGraph G) (F : Finset (Fin Q.H.m)) :
    Comp (QuotientGraph G) := by
  classical
  let H := Q.H
  let k'' := numComponents H F
  let compEquiv : Quotient (reachableSetoid H F) ≃ Fin k'' :=
    Fintype.equivFin (Quotient (reachableSetoid H F))
  let compId : Fin H.n → Fin k'' := fun v => compEquiv (Quotient.mk (reachableSetoid H F) v)
  have hcomp_surj : Function.Surjective compId := fun c => by
    obtain ⟨q, rfl⟩ := compEquiv.surjective c
    exact Quotient.inductionOn q fun v => ⟨v, rfl⟩
  have hcomp_iff : ∀ a b : Fin H.n, compId a = compId b ↔ ReachableIn H F a b := fun a b => by
    constructor
    · intro h
      have hq : Quotient.mk (reachableSetoid H F) a = Quotient.mk (reachableSetoid H F) b :=
        compEquiv.injective h
      exact Quotient.exact hq
    · intro h
      exact congrArg compEquiv (Quotient.sound h)
  let surviving : Finset (Fin H.m) := Finset.univ.filter fun e => compId (H.u e) ≠ compId (H.v e)
  let l'' := surviving.card
  let survEquiv : Fin l'' ≃ { e : Fin H.m // e ∈ surviving } :=
    (Fintype.equivFin { e : Fin H.m // e ∈ surviving }).symm.trans (Equiv.refl _) |>.symm |> fun _ =>
      (Fintype.equivFinOfCardEq (Fintype.card_coe surviving)).symm
  let u' : Fin l'' → Fin k'' := fun e => compId (H.u (survEquiv e).1)
  let v' : Fin l'' → Fin k'' := fun e => compId (H.v (survEquiv e).1)
  let w' : Fin l'' → ℝ := fun e => H.w (survEquiv e).1
  let adj' : Fin k'' → List (Fin l'') := fun x =>
    (List.finRange l'').filter fun e => decide (u' e = x ∨ v' e = x)
  have hadj_mem : ∀ x e, e ∈ adj' x ↔ u' e = x ∨ v' e = x := fun x e => by
    simp [adj', List.mem_filter, List.mem_finRange]
  have hadj_nodup : ∀ x, (adj' x).Nodup := fun x =>
    (List.nodup_finRange l'').filter _
  have hadj_sum : (∑ x : Fin k'', (adj' x).length) ≤ 2 * l'' := by
    have hlen : ∀ x : Fin k'', (adj' x).length =
        ∑ e : Fin l'', if (u' e = x ∨ v' e = x) then 1 else 0 := fun x => by
      dsimp only [adj']
      have hcount : ∀ (l : List (Fin l'')) (p : Fin l'' → Bool),
          l.Nodup → (l.filter p).length = ∑ e ∈ l.toFinset, if p e then 1 else 0 := by
        intro l p
        induction l with
        | nil => intro _; simp
        | cons a rest ih =>
          intro hn
          have ⟨han, hnr⟩ := List.nodup_cons.mp hn
          rw [List.filter_cons, List.toFinset_cons, Finset.sum_insert (by simp [han])]
          cases p a <;> simp [ih hnr] <;> omega
      rw [hcount (List.finRange l'') _ (List.nodup_finRange l'')]
      have hfin : (List.finRange l'').toFinset = Finset.univ := by
        ext e; simp
      rw [hfin]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : u' e = x ∨ v' e = x <;> simp [h]
    simp_rw [hlen]
    rw [Finset.sum_comm]
    calc ∑ e : Fin l'', ∑ x : Fin k'', (if u' e = x ∨ v' e = x then 1 else 0)
        ≤ ∑ e : Fin l'', ∑ x : Fin k'', ((if u' e = x then 1 else 0) + (if v' e = x then 1 else 0)) := by
          apply Finset.sum_le_sum; intro e _
          apply Finset.sum_le_sum; intro x _
          by_cases h1 : u' e = x <;> by_cases h2 : v' e = x <;> simp [h1, h2]
      _ = ∑ e : Fin l'', (1 + 1) := by
          apply Finset.sum_congr rfl; intro e _
          rw [Finset.sum_add_distrib]
          simp
      _ = 2 * l'' := by simp; omega
  let H' : Multigraph :=
    { n := k''
      m := l''
      u := u'
      v := v'
      w := w'
      w_nonneg := fun e => H.w_nonneg (survEquiv e).1
      adj := adj'
      adj_mem := hadj_mem
      adj_nodup := hadj_nodup
      adj_sum_len := hadj_sum }
  have hk''_pos : 1 ≤ k'' := by
    have x0 : Fin H.n := ⟨0, Q.n_pos⟩
    have : Nonempty (Quotient (reachableSetoid H F)) := ⟨Quotient.mk _ x0⟩
    exact Fintype.card_pos
  have hconn' : ∀ x y : Fin H'.n, H'.Reachable x y := by
    intro x y
    obtain ⟨a, rfl⟩ := hcomp_surj x
    obtain ⟨b, rfl⟩ := hcomp_surj y
    obtain ⟨p⟩ := Q.connected a b
    induction p with
    | nil v => exact H'.reachable_refl (compId v)
    | cons e hstep rest ih =>
      rename_i a0 b0 c0
      by_cases hsame : compId a0 = compId b0
      · rw [hsame]; exact ih
      · have hsurv : e ∈ surviving := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsame
          · exact Ne.symm hsame
        let e' : Fin H'.m := survEquiv.symm ⟨e, hsurv⟩
        have hstep' : H'.EdgeStep (compId a0) (compId b0) e' := by
          have heval : (survEquiv e').1 = e := by simp [e']
          rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨by simp [H', u', heval, hu], by simp [H', v', heval, hv]⟩
          · exact Or.inr ⟨by simp [H', u', heval, hu], by simp [H', v', heval, hv]⟩
        exact H'.reachable_trans ⟨.cons e' hstep' (.nil _)⟩ ih
  let contracted' : Finset (Fin G.m) := Q.contracted ∪ F.image Q.origEdge
  have hproj_iff : ∀ x y : Fin G.n, compId (Q.proj x) = compId (Q.proj y) ↔
      ReachableIn G contracted' x y := by
    intro x y
    rw [hcomp_iff]
    constructor
    · rintro ⟨p, hp⟩
      have hlift : ∀ {a b : Fin H.n} (q : H.Walk a b), WalkUsesOnly F q →
          ∀ x' y' : Fin G.n, Q.proj x' = a → Q.proj y' = b → ReachableIn G contracted' x' y' := by
        intro a b q
        induction q with
        | nil v =>
          intro _ x' y' hx' hy'
          have hxy : Q.proj x' = Q.proj y' := hx'.trans hy'.symm
          exact reachableIn_mono Finset.subset_union_left ((Q.proj_eq_iff x' y').mp hxy)
        | cons e hstep rest ih =>
          rename_i a0 b0 c0
          intro hq x' y' hx' hy'
          obtain ⟨heF, hrestF⟩ := hq
          obtain ⟨z', hz'⟩ := Q.proj_surj b0
          have hrestG : ReachableIn G contracted' z' y' := ih hrestF z' y' hz' hy'
          have he_mem : Q.origEdge e ∈ contracted' :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heF, rfl⟩)
          have hstepG : ReachableIn G contracted' x' z' := by
            rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have h1 : ReachableIn G Q.contracted x' (G.u (Q.origEdge e)) :=
                (Q.proj_eq_iff _ _).mp (by rw [hx', ← hu, Q.u_eq])
              have h2 : ReachableIn G Q.contracted (G.v (Q.origEdge e)) z' :=
                (Q.proj_eq_iff _ _).mp (by rw [hz', ← hv, Q.v_eq])
              exact reachableIn_trans (reachableIn_mono Finset.subset_union_left h1)
                (reachableIn_trans (reachableIn_of_edge he_mem (Or.inl ⟨rfl, rfl⟩))
                  (reachableIn_mono Finset.subset_union_left h2))
            · have h1 : ReachableIn G Q.contracted x' (G.v (Q.origEdge e)) :=
                (Q.proj_eq_iff _ _).mp (by rw [hx', ← hv, Q.v_eq])
              have h2 : ReachableIn G Q.contracted (G.u (Q.origEdge e)) z' :=
                (Q.proj_eq_iff _ _).mp (by rw [hz', ← hu, Q.u_eq])
              exact reachableIn_trans (reachableIn_mono Finset.subset_union_left h1)
                (reachableIn_trans (reachableIn_of_edge he_mem (Or.inr ⟨rfl, rfl⟩))
                  (reachableIn_mono Finset.subset_union_left h2))
          exact reachableIn_trans hstepG hrestG
      exact hlift p hp x y rfl rfl
    · rintro ⟨p, hp⟩
      induction p with
      | nil v => exact reachableIn_refl F (Q.proj v)
      | cons g hstep rest ih =>
        rename_i a0 b0 c0
        obtain ⟨hg, hrest⟩ := hp
        have hrestH := ih hrest
        rcases Finset.mem_union.mp hg with hgc | hgf
        · have heq : Q.proj a0 = Q.proj b0 :=
            (Q.proj_eq_iff a0 b0).mpr (reachableIn_of_edge hgc hstep)
          rw [heq]; exact hrestH
        · obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hgf
          have hstepH : H.EdgeStep (Q.proj a0) (Q.proj b0) e := by
            rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact Or.inl ⟨by rw [Q.u_eq, hu], by rw [Q.v_eq, hv]⟩
            · exact Or.inr ⟨by rw [Q.u_eq, hu], by rw [Q.v_eq, hv]⟩
          exact reachableIn_trans (reachableIn_of_edge heF hstepH) hrestH
  let Q' : QuotientGraph G :=
    { H := H'
      n_pos := hk''_pos
      connected := hconn'
      proj := fun x => compId (Q.proj x)
      proj_surj := hcomp_surj.comp Q.proj_surj
      origEdge := fun e => Q.origEdge (survEquiv e).1
      origEdge_inj := fun e₁ e₂ h => survEquiv.injective (Subtype.ext (Q.origEdge_inj h))
      w_eq := fun e => Q.w_eq (survEquiv e).1
      u_eq := fun e => by simp [H', u', H, Q.u_eq]
      v_eq := fun e => by simp [H', v', H, Q.v_eq]
      contracted := contracted'
      proj_eq_iff := hproj_iff
      complete := fun e hne => by
        have hneH : Q.proj (G.u e) ≠ Q.proj (G.v e) := fun h => hne (congrArg compId h)
        obtain ⟨f, rfl⟩ := Q.complete e hneH
        have hsurv : f ∈ surviving := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Q.u_eq, Q.v_eq]; exact hne
        exact ⟨survEquiv.symm ⟨f, hsurv⟩, by simp⟩ }
  -- Charge `4 * H.n + 6 * H.m` ops for DFS/BFS over `(Fin H.n, F)` and edge-endpoint scan.
  exact Comp.emitN .arrayWrite (4 * H.n + 6 * H.m) Q'

theorem contract_spec (Q : QuotientGraph G) (F : Finset (Fin Q.H.m)) :
    let res := Q.contract F
    res.val.H.n = numComponents Q.H F ∧
    res.val.H.m ≤ Q.H.m ∧
    res.val.contracted = Q.contracted ∪ F.image Q.origEdge ∧
    res.cost ≤ 4 * Q.H.n + 6 * Q.H.m := by
  classical
  unfold contract
  dsimp only
  simp only [Comp.emitN_val, Comp.emitN_cost]
  refine ⟨trivial, ?_, trivial, le_refl _⟩
  calc (Finset.univ.filter fun e : Fin Q.H.m => _).card
      ≤ (Finset.univ : Finset (Fin Q.H.m)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Q.H.m := Fintype.card_fin Q.H.m

/-- Execute component flooding, dense crossing-edge copies, and incidence scatter. -/
noncomputable def contractFromEdges (Q : QuotientGraph G) (edges : List (Fin Q.H.m)) :
    Comp (QuotientGraph G) :=by
  classical
  let H:=Q.H
  let F:=edges.toFinset
  let components:=buildStoredMSTComponents H edges
  let compId:=components.val.part
  have hcomp_surj : Function.Surjective compId :=fun p=>⟨components.val.representative p,components.val.representative_part p⟩
  have hcomp_iff := components.val.same_iff
  let table:=buildStoredContractionTable H.u H.v H.w Q.origEdge compId (List.finRange H.m)
  let localEdge : Fin table.val.rows.size→Fin H.m:=fun e=>table.val.rows[e.val].localEdge
  have entry:=table.val.entry_eq
  have entryU : ∀e,table.val.rows[e.val].source=compId (H.u (localEdge e)) :=fun e=>congrArg StoredContractionEdge.source (entry e)
  have entryV : ∀e,table.val.rows[e.val].target=compId (H.v (localEdge e)) :=fun e=>congrArg StoredContractionEdge.target (entry e)
  have entryW : ∀e,table.val.rows[e.val].weight=H.w (localEdge e) :=fun e=>congrArg StoredContractionEdge.weight (entry e)
  have entryO : ∀e,table.val.rows[e.val].original=Q.origEdge (localEdge e) :=fun e=>congrArg StoredContractionEdge.original (entry e)
  let u':=fun e : Fin table.val.rows.size=>table.val.rows[e.val].source
  let v':=fun e : Fin table.val.rows.size=>table.val.rows[e.val].target
  let adjacency:=buildIncidences u' v' (List.finRange table.val.rows.size)
  have adjvalue : ∀x,adjacency.val x=(List.finRange table.val.rows.size).filter (fun e=>decide (u' e=x ∨v' e=x)) :=buildIncidences_val _ _ _
  let H' : Multigraph:={
    n:=components.val.size
    m:=table.val.rows.size
    u:=u'
    v:=v'
    w:=fun e=>table.val.rows[e.val].weight
    w_nonneg:=fun e=>by rw [entryW];exact H.w_nonneg _
    adj:=adjacency.val
    adj_mem:=by intro x e;rw [adjvalue];simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    adj_nodup:=fun x=>by rw [adjvalue];exact (List.nodup_finRange _).filter _
    adj_sum_len:=by
      simp_rw [adjvalue]
      simpa only [List.length_finRange] using incidenceList_total_le u' v' (List.finRange table.val.rows.size) }
  have completeLocal : ∀e,compId (H.u e)≠compId (H.v e)→∃i:Fin H'.m,localEdge i=e :=by
    intro e crossing
    exact table.val.complete e (List.mem_finRange e) crossing
  have hk''_pos : 1≤H'.n :=by
    have h:=(compId ⟨0,Q.n_pos⟩).isLt
    change 1≤components.val.size
    omega
  have hconn' : ∀ x y : Fin H'.n, H'.Reachable x y := by
    intro x y
    obtain ⟨a,rfl⟩:=hcomp_surj x
    obtain ⟨b,rfl⟩:=hcomp_surj y
    obtain ⟨p⟩:=Q.connected a b
    induction p with
    | nil v=>exact H'.reachable_refl (compId v)
    | cons e step rest ih=>
      rename_i a0 b0 c0
      by_cases same : compId a0=compId b0
      · rw [same];exact ih
      · have crossing : compId (H.u e)≠compId (H.v e) :=by
          rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact same
          · exact Ne.symm same
        obtain ⟨e',he'⟩:=completeLocal e crossing
        have step' : H'.EdgeStep (compId a0) (compId b0) e' :=by
          have hu : H'.u e'=compId (H.u e) :=(entryU e').trans (congrArg (fun f=>compId (H.u f)) he')
          have hv : H'.v e'=compId (H.v e) :=(entryV e').trans (congrArg (fun f=>compId (H.v f)) he')
          rcases step with ⟨h1,h2⟩|⟨h1,h2⟩
          · exact Or.inl ⟨hu.trans (congrArg compId h1),hv.trans (congrArg compId h2)⟩
          · exact Or.inr ⟨hu.trans (congrArg compId h1),hv.trans (congrArg compId h2)⟩
        exact H'.reachable_trans ⟨.cons e' step' (.nil _)⟩ ih
  let contracted' : Finset (Fin G.m) := Q.contracted ∪ F.image Q.origEdge
  have hproj_iff : ∀ x y : Fin G.n, compId (Q.proj x) = compId (Q.proj y) ↔
      ReachableIn G contracted' x y := by
    intro x y
    rw [hcomp_iff]
    constructor
    · rintro ⟨p, hp⟩
      have hlift : ∀ {a b : Fin H.n} (q : H.Walk a b), WalkUsesOnly F q →
          ∀ x' y' : Fin G.n, Q.proj x' = a → Q.proj y' = b → ReachableIn G contracted' x' y' := by
        intro a b q
        induction q with
        | nil v =>
          intro _ x' y' hx' hy'
          have hxy : Q.proj x' = Q.proj y' := hx'.trans hy'.symm
          exact reachableIn_mono Finset.subset_union_left ((Q.proj_eq_iff x' y').mp hxy)
        | cons e hstep rest ih =>
          rename_i a0 b0 c0
          intro hq x' y' hx' hy'
          obtain ⟨heF, hrestF⟩ := hq
          obtain ⟨z', hz'⟩ := Q.proj_surj b0
          have hrestG : ReachableIn G contracted' z' y' := ih hrestF z' y' hz' hy'
          have he_mem : Q.origEdge e ∈ contracted' :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heF, rfl⟩)
          have hstepG : ReachableIn G contracted' x' z' := by
            rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have h1 : ReachableIn G Q.contracted x' (G.u (Q.origEdge e)) :=
                (Q.proj_eq_iff _ _).mp (by rw [hx', ← hu, Q.u_eq])
              have h2 : ReachableIn G Q.contracted (G.v (Q.origEdge e)) z' :=
                (Q.proj_eq_iff _ _).mp (by rw [hz', ← hv, Q.v_eq])
              exact reachableIn_trans (reachableIn_mono Finset.subset_union_left h1)
                (reachableIn_trans (reachableIn_of_edge he_mem (Or.inl ⟨rfl, rfl⟩))
                  (reachableIn_mono Finset.subset_union_left h2))
            · have h1 : ReachableIn G Q.contracted x' (G.v (Q.origEdge e)) :=
                (Q.proj_eq_iff _ _).mp (by rw [hx', ← hv, Q.v_eq])
              have h2 : ReachableIn G Q.contracted (G.u (Q.origEdge e)) z' :=
                (Q.proj_eq_iff _ _).mp (by rw [hz', ← hu, Q.u_eq])
              exact reachableIn_trans (reachableIn_mono Finset.subset_union_left h1)
                (reachableIn_trans (reachableIn_of_edge he_mem (Or.inr ⟨rfl, rfl⟩))
                  (reachableIn_mono Finset.subset_union_left h2))
          exact reachableIn_trans hstepG hrestG
      exact hlift p hp x y rfl rfl
    · rintro ⟨p, hp⟩
      induction p with
      | nil v => exact reachableIn_refl F (Q.proj v)
      | cons g hstep rest ih =>
        rename_i a0 b0 c0
        obtain ⟨hg, hrest⟩ := hp
        have hrestH := ih hrest
        rcases Finset.mem_union.mp hg with hgc | hgf
        · have heq : Q.proj a0 = Q.proj b0 :=
            (Q.proj_eq_iff a0 b0).mpr (reachableIn_of_edge hgc hstep)
          rw [heq]; exact hrestH
        · obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hgf
          have hstepH : H.EdgeStep (Q.proj a0) (Q.proj b0) e := by
            rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact Or.inl ⟨by rw [Q.u_eq, hu], by rw [Q.v_eq, hv]⟩
            · exact Or.inr ⟨by rw [Q.u_eq, hu], by rw [Q.v_eq, hv]⟩
          exact reachableIn_trans (reachableIn_of_edge heF hstepH) hrestH
  let Q' : QuotientGraph G:={
    H:=H'
    n_pos:=hk''_pos
    connected:=hconn'
    proj:=fun x=>compId (Q.proj x)
    proj_surj:=hcomp_surj.comp Q.proj_surj
    origEdge:=fun e=>table.val.rows[e.val].original
    origEdge_inj:=by
      intro a b equal
      apply table.val.local_injective (List.nodup_finRange _) 
      apply Q.origEdge_inj
      exact (entryO a).symm.trans (equal.trans (entryO b))
    w_eq:=fun e=>by
      change table.val.rows[e.val].weight=G.w table.val.rows[e.val].original
      rw [entryW,entryO]
      exact Q.w_eq _
    u_eq:=fun e=>by
      change table.val.rows[e.val].source=compId (Q.proj (G.u table.val.rows[e.val].original))
      rw [entryU,entryO,Q.u_eq]
    v_eq:=fun e=>by
      change table.val.rows[e.val].target=compId (Q.proj (G.v table.val.rows[e.val].original))
      rw [entryV,entryO,Q.v_eq]
    contracted:=contracted'
    proj_eq_iff:=hproj_iff
    complete:=by
      intro e different
      have diff : Q.proj (G.u e)≠Q.proj (G.v e):=fun h=>different (congrArg compId h)
      obtain ⟨f,rfl⟩:=Q.complete e diff
      have crossing : compId (H.u f)≠compId (H.v f):=by rw [Q.u_eq,Q.v_eq];exact different
      obtain ⟨i,hi⟩:=completeLocal f crossing
      exact ⟨i,(entryO i).trans (congrArg Q.origEdge hi)⟩ }
  exact ⟨Q',components.trace++table.trace++adjacency.trace⟩

theorem contractFromEdges_spec (Q : QuotientGraph G) (edges : List (Fin Q.H.m)) :
    let res:=Q.contractFromEdges edges
    res.val.H.n=numComponents Q.H edges.toFinset ∧
    res.val.H.m≤Q.H.m ∧
    res.val.contracted=Q.contracted ∪edges.toFinset.image Q.origEdge ∧
    res.cost≤40*Q.H.n+24*Q.H.m+12*edges.length :=by
  classical
  let components:=buildStoredMSTComponents Q.H edges
  let table:=buildStoredContractionTable Q.H.u Q.H.v Q.H.w Q.origEdge components.val.part (List.finRange Q.H.m)
  have hn:=StoredMSTComponents.size_eq Q.H edges components.val
  have hm : table.val.rows.size≤Q.H.m :=by
    simpa only [List.length_finRange] using table.val.size_le
  have hc:=buildStoredMSTComponents_cost Q.H edges
  have ht:=buildStoredContractionTable_cost Q.H.u Q.H.v Q.H.w Q.origEdge components.val.part (List.finRange Q.H.m)
  simp only [List.length_finRange] at ht
  have ha:=buildIncidences_cost
    (fun e : Fin table.val.rows.size=>table.val.rows[e.val].source)
    (fun e : Fin table.val.rows.size=>table.val.rows[e.val].target)
    (List.finRange table.val.rows.size)
  simp only [List.length_finRange] at ha
  change (buildStoredMSTComponents Q.H edges).cost≤_ at hc
  change table.cost≤17*Q.H.m at ht
  unfold contractFromEdges
  dsimp only
  refine ⟨hn,hm,rfl,?_⟩
  simp only [Comp.cost,List.length_append]
  change components.cost+table.cost+(buildIncidences _ _ _).cost≤_
  have hs:=components.val.size_le
  change components.cost≤28*Q.H.n+12*edges.length at hc
  dsimp only [table,components] at ha hs hm
  omega

end QuotientGraph

/-! ### Bounded Prim Growth Pass (Algorithm 1 & Lemma 3.4) -/

/-- Effective heap size capacity: `k'` when `B = none` (`+∞`), and `min k' b` when `B = some b`. -/
def minCap (k' : ℕ) : Option ℕ → ℕ
  | none => k'
  | some b => min k' b

theorem minCap_le_left (k' : ℕ) (B : Option ℕ) : minCap k' B ≤ k' := by
  cases B with
  | none => exact le_refl k'
  | some b => exact Nat.min_le_left k' b

/-- Edges of `H` crossing vertex subset `S`. -/
noncomputable def cutEdges (H : Multigraph) (S : Finset (Fin H.n)) : Finset (Fin H.m) := by
  classical
  exact Finset.univ.filter fun e => CrossesCut H S e

/-- Double-charging lemma (Lemma 3.4): if `Ss` is a list of pairwise disjoint vertex
sets in `H`, then `∑ S ∈ Ss, (cutEdges H S).card ≤ 2 * H.m`, because each edge has
only two endpoints and can be charged to at most two sets. -/
theorem sum_cutEdges_disjoint_le (H : Multigraph) :
    ∀ (Ss : List (Finset (Fin H.n))),
      Ss.Pairwise Disjoint →
      (Ss.map fun S => (cutEdges H S).card).sum ≤ 2 * H.m := by
  classical
  intro Ss hdisj
  have hcount : ∀ e : Fin H.m,
      (Ss.map fun S => if e ∈ cutEdges H S then 1 else 0).sum ≤ 2 := by
    intro e
    have hone : ∀ (v : Fin H.n) (Ls : List (Finset (Fin H.n))),
        Ls.Pairwise Disjoint →
        (Ls.map fun S => if v ∈ S then 1 else 0).sum ≤ 1 := by
      intro v Ls
      induction Ls with
      | nil => intro _; simp
      | cons S rest ih =>
        intro hp
        rw [List.pairwise_cons] at hp
        by_cases hv : v ∈ S
        · have hzero : (rest.map fun T => if v ∈ T then 1 else 0).sum = 0 := by
            have hall : ∀ T ∈ rest, (if v ∈ T then 1 else 0) = 0 := by
              intro T hT
              have hnot : v ∉ T := fun hvT => Finset.disjoint_left.mp (hp.1 T hT) hv hvT
              simp [hnot]
            clear ih hp hv
            induction rest with
            | nil => rfl
            | cons T ts ihr =>
              simp [hall T (by simp), ihr (fun X hX => hall X (by simp [hX]))]
          simp [hv, hzero]
        · simp [hv, ih hp.2]
    have hsplit : (Ss.map fun S => if e ∈ cutEdges H S then 1 else 0).sum ≤
        (Ss.map fun S => if H.u e ∈ S then 1 else 0).sum +
        (Ss.map fun S => if H.v e ∈ S then 1 else 0).sum := by
      clear hdisj
      induction Ss with
      | nil => simp
      | cons S rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hpt : (if e ∈ cutEdges H S then 1 else 0) ≤
            (if H.u e ∈ S then 1 else 0) + (if H.v e ∈ S then 1 else 0) := by
          by_cases hc : e ∈ cutEdges H S
          · have hcr : CrossesCut H S e := (Finset.mem_filter.mp hc).2
            rcases hcr with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hc, hu, hv]
          · simp [hc]
        omega
    have hu := hone (H.u e) Ss hdisj
    have hv := hone (H.v e) Ss hdisj
    omega
  have hswap : (Ss.map fun S => (cutEdges H S).card).sum =
      ∑ e : Fin H.m, (Ss.map fun S => if e ∈ cutEdges H S then 1 else 0).sum := by
    clear hdisj hcount
    induction Ss with
    | nil => simp
    | cons S rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
      congr 1
      simp [Finset.sum_ite]
  rw [hswap]
  calc ∑ e : Fin H.m, (Ss.map fun S => if e ∈ cutEdges H S then 1 else 0).sum
      ≤ ∑ _e : Fin H.m, 2 := Finset.sum_le_sum fun e _ => hcount e
    _ = 2 * H.m := by simp [Nat.mul_comm]

/-- Reason why a single bounded Prim growth terminated. -/
inductive GrowthExit where
  | emptyHeap
  | largeHeap
  | mergedEarlier
  deriving DecidableEq

/-- Internal state during a single growth `g` on quotient `Q`. -/
structure GrowthState (H : Multigraph) where
  heap : KnownFibHeap H.n
  bestEdge : KnownInitializableArray H.n H.m

/-- Read both endpoint cells and perform the endpoint word comparison. -/
noncomputable def readGrowthOtherEnd (H : Multigraph) (u : Fin H.n) (e : Fin H.m) : Comp (Fin H.n) :=
  Comp.bind (Comp.emitN .arrayRead 2 (H.u e,H.v e)) fun ends =>
  Comp.bind (Comp.emit .wordCmp (decide (ends.1=u))) fun first =>
    Comp.pure (if first then ends.2 else ends.1)
@[simp] theorem readGrowthOtherEnd_val (H : Multigraph) (u : Fin H.n) (e : Fin H.m) :
    (readGrowthOtherEnd H u e).val=H.otherEnd u e :=by
  by_cases same : H.u e=u <;>
    simp [readGrowthOtherEnd,Comp.bind_val',Comp.emitN_val,Comp.emit_val,Comp.pure_val,Multigraph.otherEnd,same]
@[simp] theorem readGrowthOtherEnd_cost (H : Multigraph) (u : Fin H.n) (e : Fin H.m) :
    (readGrowthOtherEnd H u e).cost=3 :=by
  simp only [readGrowthOtherEnd,Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,Comp.emitN_val,
    Comp.emit_val,Comp.pure_cost]
/-- Read the retained weight and original-edge identifier used by the heap key. -/
noncomputable def readGrowthEdgeKey {G : Multigraph} (Q : QuotientGraph G) (e : Fin Q.H.m) : Comp EdgeKey :=
  Comp.emitN .arrayRead 2 (Q.edgeKey e)
@[simp] theorem readGrowthEdgeKey_val {G : Multigraph} (Q : QuotientGraph G) (e : Fin Q.H.m) :
    (readGrowthEdgeKey Q e).val=Q.edgeKey e :=rfl
@[simp] theorem readGrowthEdgeKey_cost {G : Multigraph} (Q : QuotientGraph G) (e : Fin Q.H.m) :
    (readGrowthEdgeKey Q e).cost=2 :=rfl

/-- Scan a list of edges incident to vertex `u` in growth `g`, inserting or decreasing
boundary entries for neighbors outside growth `g`. -/
noncomputable def scanIncEdges {G : Multigraph} (Q : QuotientGraph G) (g : ℕ)
    (visited : Fin Q.H.n → Option ℕ) (u : Fin Q.H.n) :
    List (Fin Q.H.m) → GrowthState Q.H → Comp (GrowthState Q.H)
  | [], st => Comp.pure st
  | e :: rest, st =>
    Comp.bind (readGrowthOtherEnd Q.H u e) fun w =>
    Comp.bind (Comp.emit .arrayRead (visited w)) fun owner =>
    Comp.bind (Comp.emit .wordCmp (decide (owner=some g))) fun inside =>
      if inside then scanIncEdges Q g visited u rest st
      else
        Comp.bind (st.bestEdge.read w) fun cur =>
        Comp.bind (readGrowthEdgeKey Q e) fun newKey =>
          match cur with
          | none =>
            Comp.bind (st.heap.insert newKey w) fun h' =>
              Comp.bind (st.bestEdge.write w (some e)) fun be' =>
                scanIncEdges Q g visited u rest ⟨h', be'⟩
          | some eOld =>
            Comp.bind (readGrowthEdgeKey Q eOld) fun oldKey =>
            Comp.bind (edgeKeyCmp.leM oldKey newKey) fun oldLe =>
              if oldLe then scanIncEdges Q g visited u rest st
              else
                Comp.bind (st.heap.decreaseKey w newKey) fun h' =>
                  Comp.bind (st.bestEdge.write w (some e)) fun be' =>
                    scanIncEdges Q g visited u rest ⟨h', be'⟩

/-- Invariant relating the Fibonacci heap, `bestEdge`, and the scanned set `S_g`
during `scanIncEdges`. -/
structure ScanInv {G : Multigraph} (Q : QuotientGraph G) (g : ℕ)
    (visited : Fin Q.H.n → Option ℕ) (u : Fin Q.H.n) (done : List (Fin Q.H.m))
    (st : GrowthState Q.H) : Prop where
  heap_valid : st.heap.Valid
  vals_nodup : (st.heap.entries.map Prod.snd).Nodup
  entries_iff : ∀ k w, (k, w) ∈ st.heap.entries ↔ ∃ e, st.bestEdge w = some e ∧ k = Q.edgeKey e
  best_valid : ∀ w e, st.bestEdge w = some e →
    visited w ≠ some g ∧ ∃ x, visited x = some g ∧ Q.H.EdgeStep x w e
  best_le : ∀ w e, st.bestEdge w = some e →
    ∀ x f, visited x = some g → (x ≠ u ∨ f ∈ done) → Q.H.EdgeStep x w f →
      Q.edgeKey e ≤ Q.edgeKey f
  covered : ∀ x w f, visited x = some g → visited w ≠ some g → (x ≠ u ∨ f ∈ done) →
    Q.H.EdgeStep x w f → ∃ e, st.bestEdge w = some e ∧ Q.edgeKey e ≤ Q.edgeKey f

private theorem edgeStep_otherEnd_cases {H : Multigraph} {u w' : Fin H.n} {e : Fin H.m}
    (hst : H.EdgeStep u w' e) : w' = H.otherEnd u e ∨ w' = u := by
  rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; simp [Multigraph.otherEnd, h1, h2]
  · by_cases hu1 : H.u e = u
    · right; rw [← h1, hu1]
    · left; unfold Multigraph.otherEnd; rw [if_neg hu1]; exact h1.symm

private theorem scanIncEdges_spec {G : Multigraph} (Q : QuotientGraph G) (g : ℕ)
    (visited : Fin Q.H.n → Option ℕ) (u : Fin Q.H.n) (hu : visited u = some g) :
    ∀ (es done : List (Fin Q.H.m)) (st : GrowthState Q.H),
      (∀ e ∈ es, Q.H.u e = u ∨ Q.H.v e = u) →
      ScanInv Q g visited u done st →
      let res := scanIncEdges Q g visited u es st
      ScanInv Q g visited u (es ++ done) res.val ∧
      res.cost + FibHeap.potWeight edgeKeyCmp * res.val.heap.potential ≤
        FibHeap.potWeight edgeKeyCmp * st.heap.potential + 60 * es.length := by
  intro es
  induction es with
  | nil =>
    intro done st _ hinv
    exact ⟨hinv, by simp [scanIncEdges]⟩
  | cons e rest ih =>
    intro done st hinc hinv
    have he_inc : Q.H.u e = u ∨ Q.H.v e = u := hinc e (by simp)
    have hrest_inc : ∀ f ∈ rest, Q.H.u f = u ∨ Q.H.v f = u := fun f hf => hinc f (by simp [hf])
    set w := Q.H.otherEnd u e
    have hstep_uw : Q.H.EdgeStep u w e := Q.H.edgeStep_otherEnd he_inc
    unfold scanIncEdges
    dsimp only
    simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val', Comp.bind_cost', Comp.emitN_cost, List.length_cons]
    by_cases hwg : visited w = some g
    · have hwg' : visited (Q.H.otherEnd u e) = some g := hwg
      simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, hwg', ↓reduceIte]
      have hinv1 : ScanInv Q g visited u (e :: done) st :=
        { heap_valid := hinv.heap_valid
          vals_nodup := hinv.vals_nodup
          entries_iff := hinv.entries_iff
          best_valid := hinv.best_valid
          best_le := fun w' e' hbe x f hx hxd hst => by
            rcases hxd with hxu | hfd
            · exact hinv.best_le w' e' hbe x f hx (Or.inl hxu) hst
            · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
              rcases hfd with rfl | hfd'
              · have hne : w' ≠ w := fun heq => (hinv.best_valid w' e' hbe).1 (heq ▸ hwg)
                by_cases hxu : x = u
                · rw [hxu] at hst
                  rcases edgeStep_otherEnd_cases hst with h1 | h2
                  · exact absurd h1 hne
                  · exact absurd (h2 ▸ hu) (hinv.best_valid w' e' hbe).1
                · exact hinv.best_le w' e' hbe x f hx (Or.inl hxu) hst
              · exact hinv.best_le w' e' hbe x f hx (Or.inr hfd') hst
          covered := fun x w' f hx hw' hxd hst => by
            rcases hxd with hxu | hfd
            · exact hinv.covered x w' f hx hw' (Or.inl hxu) hst
            · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
              rcases hfd with rfl | hfd'
              · by_cases hxu : x = u
                · rw [hxu] at hst
                  rcases edgeStep_otherEnd_cases hst with h1 | h2
                  · exact absurd (h1 ▸ hwg) hw'
                  · exact absurd (h2 ▸ hu) hw'
                · exact hinv.covered x w' f hx hw' (Or.inl hxu) hst
              · exact hinv.covered x w' f hx hw' (Or.inr hfd') hst }
      obtain ⟨hfin, hcost⟩ := ih (e :: done) st hrest_inc hinv1
      refine ⟨?_, by omega⟩
      have heq_list : ∀ f, f ∈ rest ++ e :: done ↔ f ∈ (e :: rest) ++ done := fun f => by simp; tauto
      exact
        { heap_valid := hfin.heap_valid
          vals_nodup := hfin.vals_nodup
          entries_iff := hfin.entries_iff
          best_valid := hfin.best_valid
          best_le := fun w' e' hbe x f hx hxd hst =>
            hfin.best_le w' e' hbe x f hx (hxd.imp id (heq_list f).mpr) hst
          covered := fun x w' f hx hw' hxd hst =>
            hfin.covered x w' f hx hw' (hxd.imp id (heq_list f).mpr) hst }
    · have hwg' : visited (Q.H.otherEnd u e) ≠ some g := hwg
      simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, hwg', ↓reduceIte, Comp.bind_val', Comp.bind_cost',
        Comp.emit_val, Comp.emit_cost]
      cases hcur : st.bestEdge w with
      | none =>
        dsimp only
        simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        let h1 := (st.heap.insert (Q.edgeKey e) w).val
        let be1 := st.bestEdge.set w (some e)
        have h1_perm := KnownFibHeap.insert_entries_perm st.heap (Q.edgeKey e) w
        have h1_valid := KnownFibHeap.insert_valid st.heap (Q.edgeKey e) w
        have h1_amort := KnownFibHeap.insert_amortized st.heap (Q.edgeKey e) w
        have hw_not_in : w ∉ st.heap.entries.map Prod.snd := by
          intro hm
          obtain ⟨⟨k0, w0⟩, hmem, hweq⟩ := List.mem_map.mp hm
          dsimp only at hweq; subst hweq
          obtain ⟨e0, he0, _⟩ := (hinv.entries_iff k0 w).mp hmem
          rw [hcur] at he0; cases he0
        specialize h1_perm hw_not_in
        have h1_nodup : (h1.entries.map Prod.snd).Nodup := by
          have hp := h1_perm.map Prod.snd
          rw [hp.nodup_iff]
          exact List.nodup_cons.mpr ⟨hw_not_in, hinv.vals_nodup⟩
        have h1_iff : ∀ k w', (k, w') ∈ h1.entries ↔ ∃ e', be1 w' = some e' ∧ k = Q.edgeKey e' := by
          intro k w'
          rw [h1_perm.mem_iff, List.mem_cons]
          by_cases hww' : w' = w
          · subst hww'
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, be1, Function.update_self, Option.some.injEq, exists_eq_left']
            constructor
            · rintro (heq | hm)
              · cases heq; rfl
              · obtain ⟨e0, he0, _⟩ := (hinv.entries_iff k w).mp hm
                rw [hcur] at he0; cases he0
            · intro rfl; left; rfl
          · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, be1, Function.update_of_ne hww']
            constructor
            · rintro (heq | hm)
              · cases heq; exact absurd rfl hww'
              · exact (hinv.entries_iff k w').mp hm
            · intro h; right; exact (hinv.entries_iff k w').mpr h
        have hinv1 : ScanInv Q g visited u (e :: done) ⟨h1, be1⟩ :=
          { heap_valid := h1_valid
            vals_nodup := h1_nodup
            entries_iff := h1_iff
            best_valid := fun w' e' hbe' => by
              by_cases hww' : w' = w
              · subst hww'; simp [be1] at hbe'; subst hbe'
                exact ⟨hwg, u, hu, hstep_uw⟩
              · simp [be1, Function.update_of_ne hww'] at hbe'
                exact hinv.best_valid w' e' hbe'
            best_le := fun w' e' hbe' x f hx hxd hst => by
              by_cases hww' : w' = w
              · subst hww'; simp [be1] at hbe'; subst hbe'
                rcases hxd with hxu | hfd
                · exfalso
                  obtain ⟨e0, he0, _⟩ := hinv.covered x w f hx hwg (Or.inl hxu) hst
                  rw [hcur] at he0; cases he0
                · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                  rcases hfd with rfl | hfd'
                  · exact le_refl _
                  · exfalso
                    obtain ⟨e0, he0, _⟩ := hinv.covered x w f hx hwg (Or.inr hfd') hst
                    rw [hcur] at he0; cases he0
              · simp [be1, Function.update_of_ne hww'] at hbe'
                rcases hxd with hxu | hfd
                · exact hinv.best_le w' e' hbe' x f hx (Or.inl hxu) hst
                · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                  rcases hfd with rfl | hfd'
                  · by_cases hxu : x = u
                    · rw [hxu] at hst
                      rcases edgeStep_otherEnd_cases hst with h1' | h2'
                      · exact absurd h1' hww'
                      · exact absurd (h2' ▸ hu) (hinv.best_valid w' e' hbe').1
                    · exact hinv.best_le w' e' hbe' x f hx (Or.inl hxu) hst
                  · exact hinv.best_le w' e' hbe' x f hx (Or.inr hfd') hst
            covered := fun x w' f hx hw' hxd hst => by
              by_cases hww' : w' = w
              · subst hww'
                rcases hxd with hxu | hfd
                · exfalso
                  obtain ⟨e0, he0, _⟩ := hinv.covered x w f hx hw' (Or.inl hxu) hst
                  rw [hcur] at he0; cases he0
                · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                  rcases hfd with rfl | hfd'
                  · exact ⟨f, by simp [be1], le_refl _⟩
                  · exfalso
                    obtain ⟨e0, he0, _⟩ := hinv.covered x w f hx hw' (Or.inr hfd') hst
                    rw [hcur] at he0; cases he0
              · rcases hxd with hxu | hfd
                · obtain ⟨e0, he0, hle0⟩ := hinv.covered x w' f hx hw' (Or.inl hxu) hst
                  exact ⟨e0, by simp [be1, Function.update_of_ne hww', he0], hle0⟩
                · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                  rcases hfd with rfl | hfd'
                  · by_cases hxu : x = u
                    · rw [hxu] at hst
                      rcases edgeStep_otherEnd_cases hst with h1' | h2'
                      · exact absurd h1' hww'
                      · exact absurd (h2' ▸ hu) hw'
                    · obtain ⟨e0, he0, hle0⟩ := hinv.covered x w' f hx hw' (Or.inl hxu) hst
                      exact ⟨e0, by simp [be1, Function.update_of_ne hww', he0], hle0⟩
                  · obtain ⟨e0, he0, hle0⟩ := hinv.covered x w' f hx hw' (Or.inr hfd') hst
                    exact ⟨e0, by simp [be1, Function.update_of_ne hww', he0], hle0⟩ }
        obtain ⟨hfin, hcost⟩ := ih (e :: done) ⟨h1, be1⟩ hrest_inc hinv1
        refine ⟨?_, ?_⟩
        · have heq_list : ∀ f, f ∈ rest ++ e :: done ↔ f ∈ (e :: rest) ++ done := fun f => by simp; tauto
          exact
            { heap_valid := hfin.heap_valid
              vals_nodup := hfin.vals_nodup
              entries_iff := hfin.entries_iff
              best_valid := hfin.best_valid
              best_le := fun w' e' hbe x f hx hxd hst =>
                hfin.best_le w' e' hbe x f hx (hxd.imp id (heq_list f).mpr) hst
              covered := fun x w' f hx hw' hxd hst =>
                hfin.covered x w' f hx hw' (hxd.imp id (heq_list f).mpr) hst }
        · have hc_cb : edgeKeyCmp.costBound = 3 := rfl
          nlinarith
      | some eOld =>
        dsimp only
        simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val', Comp.bind_cost']
        have hcmp_cost := edgeKeyCmp.leM_cost (Q.edgeKey eOld) (Q.edgeKey e)
        have hc_cb : edgeKeyCmp.costBound = 3 := rfl
        by_cases holdLe : (edgeKeyCmp.leM (Q.edgeKey eOld) (Q.edgeKey e)).val = true
        · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, holdLe, ↓reduceIte]
          have hle_oe : Q.edgeKey eOld ≤ Q.edgeKey e := (edgeKeyCmp.leM_val _ _).mp holdLe
          have hinv1 : ScanInv Q g visited u (e :: done) st :=
            { heap_valid := hinv.heap_valid
              vals_nodup := hinv.vals_nodup
              entries_iff := hinv.entries_iff
              best_valid := hinv.best_valid
              best_le := fun w' e' hbe x f hx hxd hst => by
                rcases hxd with hxu | hfd
                · exact hinv.best_le w' e' hbe x f hx (Or.inl hxu) hst
                · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                  rcases hfd with rfl | hfd'
                  · by_cases hww' : w' = w
                    · subst hww'; rw [hcur] at hbe; cases hbe; exact hle_oe
                    · by_cases hxu : x = u
                      · rw [hxu] at hst
                        rcases edgeStep_otherEnd_cases hst with h1' | h2'
                        · exact absurd h1' hww'
                        · exact absurd (h2' ▸ hu) (hinv.best_valid w' e' hbe).1
                      · exact hinv.best_le w' e' hbe x f hx (Or.inl hxu) hst
                  · exact hinv.best_le w' e' hbe x f hx (Or.inr hfd') hst
              covered := fun x w' f hx hw' hxd hst => by
                rcases hxd with hxu | hfd
                · exact hinv.covered x w' f hx hw' (Or.inl hxu) hst
                · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                  rcases hfd with rfl | hfd'
                  · by_cases hww' : w' = w
                    · subst hww'; exact ⟨eOld, hcur, hle_oe⟩
                    · by_cases hxu : x = u
                      · rw [hxu] at hst
                        rcases edgeStep_otherEnd_cases hst with h1' | h2'
                        · exact absurd h1' hww'
                        · exact absurd (h2' ▸ hu) hw'
                      · exact hinv.covered x w' f hx hw' (Or.inl hxu) hst
                  · exact hinv.covered x w' f hx hw' (Or.inr hfd') hst }
          obtain ⟨hfin, hcost⟩ := ih (e :: done) st hrest_inc hinv1
          refine ⟨?_, by nlinarith⟩
          have heq_list : ∀ f, f ∈ rest ++ e :: done ↔ f ∈ (e :: rest) ++ done := fun f => by simp; tauto
          exact
            { heap_valid := hfin.heap_valid
              vals_nodup := hfin.vals_nodup
              entries_iff := hfin.entries_iff
              best_valid := hfin.best_valid
              best_le := fun w' e' hbe x f hx hxd hst =>
                hfin.best_le w' e' hbe x f hx (hxd.imp id (heq_list f).mpr) hst
              covered := fun x w' f hx hw' hxd hst =>
                hfin.covered x w' f hx hw' (hxd.imp id (heq_list f).mpr) hst }
        · have holdLeF : (edgeKeyCmp.leM (Q.edgeKey eOld) (Q.edgeKey e)).val = false :=
            Bool.eq_false_iff.mpr holdLe
          simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, holdLeF, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
            Comp.emit_val, Comp.emit_cost]
          have hle_eo : Q.edgeKey e ≤ Q.edgeKey eOld :=
            le_of_not_ge fun h => holdLe ((edgeKeyCmp.leM_val _ _).mpr h)
          have hmem_w : ∃ k0, (k0, w) ∈ st.heap.entries :=
            ⟨Q.edgeKey eOld, (hinv.entries_iff _ _).mpr ⟨eOld, hcur, rfl⟩⟩
          have hle_all : ∀ k0, (k0, w) ∈ st.heap.entries → Q.edgeKey e ≤ k0 := by
            intro k0 hk0
            obtain ⟨e0, he0, rfl⟩ := (hinv.entries_iff k0 w).mp hk0
            rw [hcur] at he0; cases he0; exact hle_eo
          let h1 := (st.heap.decreaseKey w (Q.edgeKey e)).val
          let be1 := st.bestEdge.set w (some e)
          have h1_valid := KnownFibHeap.decreaseKey_valid st.heap w (Q.edgeKey e)
          have h1_amort := KnownFibHeap.decreaseKey_amortized st.heap w (Q.edgeKey e) hle_all
          obtain ⟨oldK, restE, hperm_old, hperm_new⟩ :=
            KnownFibHeap.decreaseKey_entries_perm st.heap w (Q.edgeKey e) hmem_w hle_all
          have h1_nodup : (h1.entries.map Prod.snd).Nodup := by
            have hp1 := hperm_old.map Prod.snd
            have hp2 := hperm_new.map Prod.snd
            rw [hp2.nodup_iff]
            exact hp1.nodup_iff.mp hinv.vals_nodup
          have hw_not_rest : ∀ k0, (k0, w) ∉ restE := by
            intro k0 hk0
            have hnd := (hperm_old.map Prod.snd).nodup_iff.mp hinv.vals_nodup
            have hwn : w ∉ restE.map Prod.snd := (List.nodup_cons.mp hnd).1
            exact hwn (List.mem_map.mpr ⟨(k0, w), hk0, rfl⟩)
          have h1_iff : ∀ k w', (k, w') ∈ h1.entries ↔ ∃ e', be1 w' = some e' ∧ k = Q.edgeKey e' := by
            intro k w'
            rw [hperm_new.mem_iff, List.mem_cons]
            by_cases hww' : w' = w
            · subst hww'
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, be1, Function.update_self, Option.some.injEq, exists_eq_left']
              constructor
              · rintro (heq | hm)
                · cases heq; rfl
                · exact absurd hm (hw_not_rest k)
              · intro rfl; left; rfl
            · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, be1, Function.update_of_ne hww']
              constructor
              · rintro (heq | hm)
                · cases heq; exact absurd rfl hww'
                · exact (hinv.entries_iff k w').mp (hperm_old.mem_iff.mpr (List.mem_cons_of_mem _ hm))
              · intro h
                have hm := hperm_old.mem_iff.mp ((hinv.entries_iff k w').mpr h)
                simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hm
                rcases hm with heq | hm'
                · cases heq; exact absurd rfl hww'
                · right; exact hm'
          have hinv1 : ScanInv Q g visited u (e :: done) ⟨h1, be1⟩ :=
            { heap_valid := h1_valid
              vals_nodup := h1_nodup
              entries_iff := h1_iff
              best_valid := fun w' e' hbe' => by
                by_cases hww' : w' = w
                · subst hww'; simp [be1] at hbe'; subst hbe'
                  exact ⟨hwg, u, hu, hstep_uw⟩
                · simp [be1, Function.update_of_ne hww'] at hbe'
                  exact hinv.best_valid w' e' hbe'
              best_le := fun w' e' hbe' x f hx hxd hst => by
                by_cases hww' : w' = w
                · subst hww'; simp [be1] at hbe'; subst hbe'
                  rcases hxd with hxu | hfd
                  · exact le_trans hle_eo (hinv.best_le w eOld hcur x f hx (Or.inl hxu) hst)
                  · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                    rcases hfd with rfl | hfd'
                    · exact le_refl _
                    · exact le_trans hle_eo (hinv.best_le w eOld hcur x f hx (Or.inr hfd') hst)
                · simp [be1, Function.update_of_ne hww'] at hbe'
                  rcases hxd with hxu | hfd
                  · exact hinv.best_le w' e' hbe' x f hx (Or.inl hxu) hst
                  · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                    rcases hfd with rfl | hfd'
                    · by_cases hxu : x = u
                      · rw [hxu] at hst
                        rcases edgeStep_otherEnd_cases hst with h1' | h2'
                        · exact absurd h1' hww'
                        · exact absurd (h2' ▸ hu) (hinv.best_valid w' e' hbe').1
                      · exact hinv.best_le w' e' hbe' x f hx (Or.inl hxu) hst
                    · exact hinv.best_le w' e' hbe' x f hx (Or.inr hfd') hst
              covered := fun x w' f hx hw' hxd hst => by
                by_cases hww' : w' = w
                · subst hww'
                  rcases hxd with hxu | hfd
                  · obtain ⟨e0, he0, hle0⟩ := hinv.covered x w f hx hw' (Or.inl hxu) hst
                    rw [hcur] at he0; cases he0
                    exact ⟨e, by simp [be1], le_trans hle_eo hle0⟩
                  · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                    rcases hfd with rfl | hfd'
                    · exact ⟨f, by simp [be1], le_refl _⟩
                    · obtain ⟨e0, he0, hle0⟩ := hinv.covered x w f hx hw' (Or.inr hfd') hst
                      rw [hcur] at he0; cases he0
                      exact ⟨e, by simp [be1], le_trans hle_eo hle0⟩
                · rcases hxd with hxu | hfd
                  · obtain ⟨e0, he0, hle0⟩ := hinv.covered x w' f hx hw' (Or.inl hxu) hst
                    exact ⟨e0, by simp [be1, Function.update_of_ne hww', he0], hle0⟩
                  · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hfd
                    rcases hfd with rfl | hfd'
                    · by_cases hxu : x = u
                      · rw [hxu] at hst
                        rcases edgeStep_otherEnd_cases hst with h1' | h2'
                        · exact absurd h1' hww'
                        · exact absurd (h2' ▸ hu) hw'
                      · obtain ⟨e0, he0, hle0⟩ := hinv.covered x w' f hx hw' (Or.inl hxu) hst
                        exact ⟨e0, by simp [be1, Function.update_of_ne hww', he0], hle0⟩
                    · obtain ⟨e0, he0, hle0⟩ := hinv.covered x w' f hx hw' (Or.inr hfd') hst
                      exact ⟨e0, by simp [be1, Function.update_of_ne hww', he0], hle0⟩ }
          obtain ⟨hfin, hcost⟩ := ih (e :: done) ⟨h1, be1⟩ hrest_inc hinv1
          refine ⟨?_, ?_⟩
          · have heq_list : ∀ f, f ∈ rest ++ e :: done ↔ f ∈ (e :: rest) ++ done := fun f => by simp; tauto
            exact
              { heap_valid := hfin.heap_valid
                vals_nodup := hfin.vals_nodup
                entries_iff := hfin.entries_iff
                best_valid := hfin.best_valid
                best_le := fun w' e' hbe x f hx hxd hst =>
                  hfin.best_le w' e' hbe x f hx (hxd.imp id (heq_list f).mpr) hst
                covered := fun x w' f hx hw' hxd hst =>
                  hfin.covered x w' f hx hw' (hxd.imp id (heq_list f).mpr) hst }
          · nlinarith

/-- Result of a single bounded Prim growth starting from an unvisited vertex. -/
structure GrowthResult (H : Multigraph) where
  visited : Fin H.n → Option ℕ
  selected : List (Fin H.m)
  exitReason : GrowthExit
  mergedTarget : Option (Fin H.n)

/-- Whether heap size `sz` strictly exceeds a finite limit `B`. -/
def exceedsLimit (B : Option ℕ) (sz : ℕ) : Bool :=
  match B with
  | none => false
  | some b => decide (b < sz)

/-- Read the actual stored heap-size word and perform both stopping comparisons. -/
noncomputable def readGrowthStatus {n : ℕ} (B : Option ℕ) (heap : KnownFibHeap n) : Comp (Bool×Bool) :=
  Comp.bind (Comp.emit .arrayRead heap.size) fun size =>
  Comp.bind (Comp.emit .wordCmp (decide (size=0))) fun empty =>
  Comp.bind (Comp.emit .wordCmp (exceedsLimit B size)) fun large =>Comp.pure (empty,large)
@[simp] theorem readGrowthStatus_val {n : ℕ} (B : Option ℕ) (heap : KnownFibHeap n) :
    (readGrowthStatus B heap).val=(heap.isEmpty,exceedsLimit B heap.size) :=rfl
@[simp] theorem readGrowthStatus_cost {n : ℕ} (B : Option ℕ) (heap : KnownFibHeap n) :
    (readGrowthStatus B heap).cost=3 :=rfl

/-- Dispatch on the returned cached-size tests. Branches are thunks so only
one branch executes. Whole-block equations avoid rewriting inside comparison
instance arguments in the growth proof. -/
noncomputable def dispatchGrowthStatus {n : ℕ} {α : Type} (B : Option ℕ) (heap : KnownFibHeap n)
    (empty large active : Unit → Comp α) : Comp α :=
  Comp.bind (readGrowthStatus B heap) fun status =>
    if status.1 then empty () else if status.2 then large () else active ()
@[simp] theorem dispatchGrowthStatus_val {n : ℕ} {α : Type} (B : Option ℕ) (heap : KnownFibHeap n)
    (empty large active : Unit → Comp α) :
    (dispatchGrowthStatus B heap empty large active).val=
      (if heap.isEmpty then empty () else if exceedsLimit B heap.size then large () else active ()).val :=rfl
@[simp] theorem dispatchGrowthStatus_cost {n : ℕ} {α : Type} (B : Option ℕ) (heap : KnownFibHeap n)
    (empty large active : Unit → Comp α) :
    (dispatchGrowthStatus B heap empty large active).cost=3+
      (if heap.isEmpty then empty () else if exceedsLimit B heap.size then large () else active ()).cost :=by
  unfold dispatchGrowthStatus
  rw [Comp.bind_cost',readGrowthStatus_cost]
  rfl

/-- Inner `while` loop of Algorithm 1 (`GrowthPass`) for a single growth identifier `g`. -/
noncomputable def runGrowthLoop {G : Multigraph} (Q : QuotientGraph G) (B : Option ℕ) (g : ℕ) :
    ℕ → Fin Q.H.n → (Fin Q.H.n → Option ℕ) → GrowthState Q.H → List (Fin Q.H.m) →
    Comp (GrowthResult Q.H)
  | 0, _, visited, _, sel => Comp.pure ⟨visited, sel, .emptyHeap, none⟩
  | fuel + 1, u, visited, st, sel =>
    let vis1 := Function.update visited u (some g)
    Comp.bind (Comp.emit .arrayWrite ()) fun _ =>
    Comp.bind (scanIncEdges Q g vis1 u (Q.H.adj u) st) fun st1 =>
      dispatchGrowthStatus B st1.heap
        (fun _ =>Comp.pure ⟨vis1,sel,.emptyHeap,none⟩)
        (fun _ =>Comp.pure ⟨vis1,sel,.largeHeap,none⟩)
        (fun _ =>
          Comp.bind st1.heap.extractMin fun ext =>
            match ext with
            | none =>Comp.pure ⟨vis1,sel,.emptyHeap,none⟩
            | some (_,v,h2) =>
              Comp.bind (st1.bestEdge.read v) fun entry =>
              Comp.bind (Comp.emit .arrayWrite (match entry with | some e => e :: sel | none => sel)) fun selected =>
              Comp.bind (st1.bestEdge.write v none) fun best =>
              Comp.bind (Comp.emit .arrayRead ()) fun _ =>
                if (vis1 v).isSome then Comp.pure ⟨vis1,selected,.mergedEarlier,some v⟩
                else runGrowthLoop Q B g fuel v vis1 ⟨h2,best⟩ selected)

/-- Number of unvisited vertices in `visited`. -/
def unvisitedCount {k : ℕ} (visited : Fin k → Option ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin k => (visited x).isNone).card

/-- Set of vertices visited in growth `g`. -/
def growthSet {k : ℕ} (visited : Fin k → Option ℕ) (g : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun x : Fin k => visited x = some g

private theorem fibHeap_size_le_of_nodup {k : ℕ}
    (h : KnownFibHeap k) (hnd : (h.entries.map Prod.snd).Nodup) : h.size ≤ k := by
  have hlen : h.entries.length=h.size :=KnownFibHeap.entries_length h
  have hcard : (h.entries.map Prod.snd).length ≤ Fintype.card (Fin k) := hnd.length_le_card
  rw [List.length_map, hlen, Fintype.card_fin] at hcard
  exact hcard

private theorem runGrowthLoop_spec {G : Multigraph} (Q : QuotientGraph G)
    (hconnG : ∀ x y : Fin G.n, G.Reachable x y) (hnG : 1 ≤ G.n)
    (B : Option ℕ) (g : ℕ) (u₀ : Fin Q.H.n) (vis0 : Fin Q.H.n → Option ℕ)
    (hvis0_fresh : ∀ x, vis0 x ≠ some g) :
    ∀ (fuel : ℕ) (u : Fin Q.H.n) (visited : Fin Q.H.n → Option ℕ)
      (st : GrowthState Q.H) (sel : List (Fin Q.H.m)),
      unvisitedCount visited ≤ fuel →
      visited u = none →
      (∀ x, (vis0 x).isSome → visited x = vis0 x) →
      (∀ x, visited x = some g → vis0 x = none) →
      (∀ x, visited x ≠ vis0 x → visited x = some g) →
      -- `u` is connected to `u₀` in `sel` (unless `u = u₀`), and all `growthSet visited g` are connected to `u₀`:
      (∀ x, visited x = some g → ReachableIn Q.H sel.toFinset u₀ x) →
      ReachableIn Q.H sel.toFinset u₀ u →
      -- Every edge in `sel` is in `canonicalMST`, `sel.Nodup`, and endpoints are already visited or `u`:
      (∀ e ∈ sel, Q.origEdge e ∈ (canonicalMST G hconnG hnG).edges) →
      sel.Nodup →
      (∀ e ∈ sel, ((vis0 (Q.H.u e)).isSome ∧ (vis0 (Q.H.v e)).isSome) ∨
                  ((visited (Q.H.u e) = some g ∨ Q.H.u e = u) ∧
                   (visited (Q.H.v e) = some g ∨ Q.H.v e = u))) →
      -- Heap & `bestEdge` correspond to the boundary of `growthSet visited g`, with `u` not in heap:
      st.heap.Valid →
      (st.heap.entries.map Prod.snd).Nodup →
      (∀ k w, (k, w) ∈ st.heap.entries ↔ ∃ e, st.bestEdge w = some e ∧ k = Q.edgeKey e) →
      st.bestEdge u = none →
      (∀ w e, st.bestEdge w = some e →
        visited w ≠ some g ∧ ∃ x, visited x = some g ∧ Q.H.EdgeStep x w e) →
      (∀ w e, st.bestEdge w = some e →
        ∀ x f, visited x = some g → Q.H.EdgeStep x w f → Q.edgeKey e ≤ Q.edgeKey f) →
      (∀ x w f, visited x = some g → visited w ≠ some g → w ≠ u →
        Q.H.EdgeStep x w f → ∃ e, st.bestEdge w = some e ∧ Q.edgeKey e ≤ Q.edgeKey f) →
      let res := runGrowthLoop Q B g fuel u visited st sel
      let newS := Finset.univ.filter fun x => res.val.visited x = some g ∧ visited x = none
      (∀ x, (visited x).isSome → res.val.visited x = visited x) ∧
      (∀ x, res.val.visited x ≠ visited x → res.val.visited x = some g ∧ visited x = none) ∧
      res.val.visited u = some g ∧
      (∀ e ∈ sel, e ∈ res.val.selected) ∧
      (∀ e ∈ res.val.selected, Q.origEdge e ∈ (canonicalMST G hconnG hnG).edges) ∧
      res.val.selected.Nodup ∧
      (∀ e ∈ res.val.selected, (res.val.visited (Q.H.u e)).isSome ∧ (res.val.visited (Q.H.v e)).isSome) ∧
      (∀ x, res.val.visited x = some g → ReachableIn Q.H res.val.selected.toFinset u₀ x) ∧
      (match res.val.exitReason with
        | .emptyHeap => ∀ x : Fin Q.H.n, res.val.visited x = some g
        | .largeHeap => ∀ b, B = some b → b < (cutEdges Q.H (growthSet res.val.visited g)).card
        | .mergedEarlier => ∃ v, res.val.mergedTarget = some v ∧ (vis0 v).isSome ∧
            ReachableIn Q.H res.val.selected.toFinset u₀ v) ∧
      (B = none → res.val.exitReason ≠ .largeHeap) ∧
      res.cost ≤ FibHeap.potWeight edgeKeyCmp * st.heap.potential +
        60 * (∑ x ∈ newS, (Q.H.adj x).length) +
        70 * newS.card * (1 + Nat.clog 2 (minCap Q.H.n B + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u visited _ _ hfuel hu_none
    exfalso
    have hpos : 0 < unvisitedCount visited := by
      unfold unvisitedCount
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu_none]⟩⟩
    omega
  | succ fuel ih =>
    intro u visited st sel hfuel hu_none hpres0 hfresh0 hdiff0 hreach_g hreach_u
      hmst hnd hends hv_h hnd_h hiff_h hbe_u hbv_h hble_h hcov_h
    let vis1 := Function.update visited u (some g)
    have Hvis1_u : vis1 u = some g := Function.update_self u (some g) visited
    have Hvis1_ne : ∀ x, x ≠ u → vis1 x = visited x := fun x hne => Function.update_of_ne hne (some g) visited
    have hunvis_lt : unvisitedCount vis1 + 1 = unvisitedCount visited := by
      unfold unvisitedCount
      have hset : Finset.univ.filter (fun x => (visited x).isNone) =
          insert u (Finset.univ.filter fun x => (vis1 x).isNone) := by
        ext x; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hxu : x = u
        · subst hxu; simp [hu_none]
        · simp [Hvis1_ne x hxu, hxu]
      rw [hset, Finset.card_insert_of_notMem]
      simp [Hvis1_u]
    -- `ScanInv` before scanning `Q.H.adj u` (with `done = []`):
    have hscan0 : ScanInv Q g vis1 u [] st :=
      { heap_valid := hv_h
        vals_nodup := hnd_h
        entries_iff := hiff_h
        best_valid := fun w e hbe => by
          have hwu : w ≠ u := fun heq => by rw [heq, hbe_u] at hbe; cases hbe
          obtain ⟨hwng, x, hxg, hst⟩ := hbv_h w e hbe
          have hxu : x ≠ u := fun heq => by rw [heq, hu_none] at hxg; cases hxg
          exact ⟨by rw [Hvis1_ne w hwu]; exact hwng, x, by rw [Hvis1_ne x hxu]; exact hxg, hst⟩
        best_le := fun w e hbe x f hx hxd hst => by
          rcases hxd with hxu | hnil
          · rw [Hvis1_ne x hxu] at hx
            exact hble_h w e hbe x f hx hst
          · simp at hnil
        covered := fun x w f hx hw hxd hst => by
          rcases hxd with hxu | hnil
          · rw [Hvis1_ne x hxu] at hx
            have hwu : w ≠ u := fun heq => hw (heq ▸ Hvis1_u)
            rw [Hvis1_ne w hwu] at hw
            exact hcov_h x w f hx hw hwu hst
          · simp at hnil }
    have hadj_inc : ∀ e ∈ Q.H.adj u, Q.H.u e = u ∨ Q.H.v e = u :=
      fun e he => (Q.H.adj_mem u e).mp he
    obtain ⟨hscan1, hscan_cost⟩ := scanIncEdges_spec Q g vis1 u Hvis1_u (Q.H.adj u) [] st hadj_inc hscan0
    dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1] at hscan_cost
    set st1 := (scanIncEdges Q g vis1 u (Q.H.adj u) st).val
    -- Simplify `hscan1` since `done = Q.H.adj u ++ []` covers ALL edges incident to `u`:
    have hscan1_best_le : ∀ w e, st1.bestEdge w = some e →
        ∀ x f, vis1 x = some g → Q.H.EdgeStep x w f → Q.edgeKey e ≤ Q.edgeKey f := by
      intro w e hbe x f hx hst
      apply hscan1.best_le w e hbe x f hx _ hst
      by_cases hxu : x = u
      · right; subst hxu; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.append_nil]
        exact (Q.H.adj_mem x f).mpr (by rcases hst with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2)
      · exact Or.inl hxu
    have hscan1_covered : ∀ x w f, vis1 x = some g → vis1 w ≠ some g →
        Q.H.EdgeStep x w f → ∃ e, st1.bestEdge w = some e ∧ Q.edgeKey e ≤ Q.edgeKey f := by
      intro x w f hx hw hst
      apply hscan1.covered x w f hx hw _ hst
      by_cases hxu : x = u
      · right; subst hxu; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.append_nil]
        exact (Q.H.adj_mem x f).mpr (by rcases hst with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2)
      · exact Or.inl hxu
    have hvis1_reach : ∀ x, vis1 x = some g → ReachableIn Q.H sel.toFinset u₀ x := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu; exact hreach_u
      · rw [Hvis1_ne x hxu] at hx; exact hreach_g x hx
    have hvis1_ends_strong : ∀ e ∈ sel,
        ((vis0 (Q.H.u e)).isSome ∧ (vis0 (Q.H.v e)).isSome) ∨
        (vis1 (Q.H.u e) = some g ∧ vis1 (Q.H.v e) = some g) := by
      intro e he
      rcases hends e he with h0 | ⟨hu1, hv1⟩
      · exact Or.inl h0
      · right
        constructor
        · rcases hu1 with h1 | h2
          · by_cases h : Q.H.u e = u
            · rw [h, Hvis1_u]
            · rw [Hvis1_ne _ h]; exact h1
          · rw [h2, Hvis1_u]
        · rcases hv1 with h1 | h2
          · by_cases h : Q.H.v e = u
            · rw [h, Hvis1_u]
            · rw [Hvis1_ne _ h]; exact h1
          · rw [h2, Hvis1_u]
    have hvis1_ends : ∀ e ∈ sel, (vis1 (Q.H.u e)).isSome ∧ (vis1 (Q.H.v e)).isSome := by
      intro e he
      rcases hvis1_ends_strong e he with ⟨hu0, hv0⟩ | ⟨hug, hvg⟩
      · have h1 : vis1 (Q.H.u e) = vis0 (Q.H.u e) := by
          have hne : Q.H.u e ≠ u := fun h => by
            have := hpres0 (Q.H.u e) hu0; rw [h, hu_none] at this; rw [h, ← this] at hu0; simp at hu0
          rw [Hvis1_ne _ hne]; exact hpres0 _ hu0
        have h2 : vis1 (Q.H.v e) = vis0 (Q.H.v e) := by
          have hne : Q.H.v e ≠ u := fun h => by
            have := hpres0 (Q.H.v e) hv0; rw [h, hu_none] at this; rw [h, ← this] at hv0; simp at hv0
          rw [Hvis1_ne _ hne]; exact hpres0 _ hv0
        exact ⟨by rw [h1]; exact hu0, by rw [h2]; exact hv0⟩
      · exact ⟨by rw [hug]; rfl, by rw [hvg]; rfl⟩
    have hnewS_single : (Finset.univ.filter fun x => vis1 x = some g ∧ visited x = none) = {u} := by
      ext x; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hxu : x = u
      · subst hxu; simp [Hvis1_u, hu_none]
      · simp [Hvis1_ne x hxu, hxu]
        intro h; rw [h]; simp
    -- Case 1: heap is empty
    by_cases hempty : st1.heap.isEmpty = true
    · have hempty_u : (scanIncEdges Q g (Function.update visited u (some g)) u (Q.H.adj u) st).val.heap.isEmpty = true := hempty
      have hres_val : (runGrowthLoop Q B g (fuel + 1) u visited st sel).val =
          ⟨vis1, sel, .emptyHeap, none⟩ := by
        unfold runGrowthLoop
        simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val']
        rw [if_pos hempty_u]; rfl
      have hres_cost : (runGrowthLoop Q B g (fuel + 1) u visited st sel).cost =
          1 + (scanIncEdges Q g vis1 u (Q.H.adj u) st).cost + 3 := by
        unfold runGrowthLoop
        simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost]
        rw [if_pos hempty_u]
        simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.pure_cost]
        dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1]; omega
      dsimp only
      rw [hres_val, hres_cost]
      have hroots_nil : st1.heap.roots = [] := List.isEmpty_iff.mp ((KnownFibHeap.isEmpty_roots st1.heap).symm.trans hempty)
      have hall_g : ∀ x : Fin Q.H.n, vis1 x = some g := by
        intro x
        obtain ⟨p⟩ := Q.connected u x
        have hstep_stay : ∀ {a b : Fin Q.H.n} (q : Q.H.Walk a b), vis1 a = some g → vis1 b = some g := by
          intro a b q
          induction q with
          | nil _ => exact id
          | cons f hst rest ihq =>
            intro ha
            apply ihq
            by_contra hnb
            obtain ⟨e0, he0, _⟩ := hscan1_covered _ _ f ha hnb hst
            have hmem : (Q.edgeKey e0, _) ∈ st1.heap.entries :=
              (hscan1.entries_iff _ _).mpr ⟨e0, he0, rfl⟩
            have emptyEntries : st1.heap.entries=[] := by
              change FibTree.entriesList st1.heap.roots=[]
              rw [hroots_nil]
              rfl
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, emptyEntries,List.not_mem_nil] at hmem
        exact hstep_stay p Hvis1_u
      refine ⟨fun x hx => Hvis1_ne x (fun h => by rw [h, hu_none] at hx; simp at hx),
        fun x hx => by
          by_cases hxu : x = u
          · subst hxu; exact ⟨Hvis1_u, hu_none⟩
          · exact absurd (Hvis1_ne x hxu) hx,
        Hvis1_u, fun e he => he, hmst, hnd, hvis1_ends, hvis1_reach, hall_g,
        (fun _ h => by cases h), ?_⟩
      rw [hnewS_single]; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Finset.sum_singleton, Finset.card_singleton, mul_one]
      have hpot_nn : 0 ≤ FibHeap.potWeight edgeKeyCmp * st1.heap.potential := Nat.zero_le _
      dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1] at hscan_cost ⊢
      omega
    · -- Case 2: heap size exceeds finite B
      have hempty_u : ¬ (scanIncEdges Q g (Function.update visited u (some g)) u (Q.H.adj u) st).val.heap.isEmpty = true := hempty
      by_cases hlarge : exceedsLimit B st1.heap.size = true
      · have hlarge_u : exceedsLimit B (scanIncEdges Q g (Function.update visited u (some g)) u (Q.H.adj u) st).val.heap.size = true := hlarge
        have hres_val : (runGrowthLoop Q B g (fuel + 1) u visited st sel).val =
            ⟨vis1, sel, .largeHeap, none⟩ := by
          unfold runGrowthLoop
          simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val']
          rw [if_neg hempty_u, if_pos hlarge_u]; rfl
        have hres_cost : (runGrowthLoop Q B g (fuel + 1) u visited st sel).cost =
            1 + (scanIncEdges Q g vis1 u (Q.H.adj u) st).cost + 3 := by
          unfold runGrowthLoop
          simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost]
          rw [if_neg hempty_u, if_pos hlarge_u]
          simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.pure_cost]
          dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1]; omega
        dsimp only
        rw [hres_val, hres_cost]
        have hB_some : ∀ b, B = some b → b < (cutEdges Q.H (growthSet vis1 g)).card := by
          classical
          intro b hB
          rw [hB] at hlarge
          have hblt : b < st1.heap.size := of_decide_eq_true hlarge
          have hlen : st1.heap.entries.length = st1.heap.size :=
            KnownFibHeap.entries_length st1.heap
          let S := growthSet vis1 g
          -- Inject each entry `(k, w)` in `st1.heap.entries` to its distinct cut edge `e_w ∈ cutEdges Q.H S`:
          let inHeap : Finset (Fin Q.H.n) := (st1.heap.entries.map Prod.snd).toFinset
          have hcard_inHeap : inHeap.card = st1.heap.size := by
            rw [List.toFinset_card_of_nodup hscan1.vals_nodup, List.length_map, hlen]
          have hcard_le : inHeap.card ≤ (cutEdges Q.H S).card := by
            -- Map each `w ∈ inHeap` to its edge `e_w` with `st1.bestEdge w = some e_w`:
            have hex : ∀ w ∈ inHeap, ∃ e ∈ cutEdges Q.H S, st1.bestEdge w = some e := by
              intro w hw
              have hm := List.mem_toFinset.mp hw
              obtain ⟨⟨k0, w0⟩, hmem, rfl⟩ := List.mem_map.mp hm
              obtain ⟨e0, he0, _⟩ := (hscan1.entries_iff k0 w0).mp hmem
              obtain ⟨hwng, x, hxg, hst⟩ := hscan1.best_valid w0 e0 he0
              refine ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he0⟩
              exact crossesCut_of_edgeStep hst (Or.inl ⟨by simp [S, growthSet, hxg], by simp [S, growthSet, hwng]⟩)
            let f : Fin Q.H.n → Fin Q.H.m := fun w =>
              match st1.bestEdge w with | some e => e | none => ⟨0, by
                have hpos : 0 < inHeap.card := by omega
                obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hpos
                obtain ⟨e0, _, _⟩ := hex w0 hw0
                have := e0.isLt; omega⟩
            have hmaps : Set.MapsTo f (inHeap : Set (Fin Q.H.n)) (cutEdges Q.H S : Set (Fin Q.H.m)) := by
              intro w hw
              obtain ⟨e0, he0_cut, he0_be⟩ := hex w hw
              change (match st1.bestEdge w with | some e => e | none => _) ∈ cutEdges Q.H S
              rw [he0_be]; exact he0_cut
            have hinj : Set.InjOn f (inHeap : Set (Fin Q.H.n)) := by
              intro w₁ hw₁ w₂ hw₂ heq
              obtain ⟨e₁, _, hbe₁⟩ := hex w₁ hw₁
              obtain ⟨e₂, _, hbe₂⟩ := hex w₂ hw₂
              have he12 : e₁ = e₂ := by
                change (match st1.bestEdge w₁ with | some e => e | none => _) =
                       (match st1.bestEdge w₂ with | some e => e | none => _) at heq
                rw [hbe₁, hbe₂] at heq; exact heq
              subst he12
              obtain ⟨hw₁ng, x₁, hx₁g, hst₁⟩ := hscan1.best_valid w₁ e₁ hbe₁
              obtain ⟨hw₂ng, x₂, hx₂g, hst₂⟩ := hscan1.best_valid w₂ e₁ hbe₂
              rcases hst₁ with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hst₂ with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
              · rw [← hv1, hv2]
              · exfalso; exact hw₁ng (by rw [← hv1, hv2]; exact hx₂g)
              · exfalso; exact hw₂ng (by rw [← hv2, hv1]; exact hx₁g)
              · rw [← hu1, hu2]
            exact Finset.card_le_card_of_injOn f hmaps hinj
          dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, S] at hcard_le
          omega
        refine ⟨fun x hx => Hvis1_ne x (fun h => by rw [h, hu_none] at hx; simp at hx),
          fun x hx => by
            by_cases hxu : x = u
            · subst hxu; exact ⟨Hvis1_u, hu_none⟩
            · exact absurd (Hvis1_ne x hxu) hx,
          Hvis1_u, fun e he => he, hmst, hnd, hvis1_ends, hvis1_reach, hB_some,
          (fun hB => by rw [hB] at hlarge; simp [exceedsLimit] at hlarge), ?_⟩
        rw [hnewS_single]; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Finset.sum_singleton, Finset.card_singleton, mul_one]
        have hpot_nn : 0 ≤ FibHeap.potWeight edgeKeyCmp * st1.heap.potential := Nat.zero_le _
        dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1] at hscan_cost ⊢
        omega
      · -- Case 3: extract minimum edge `(kMin, v)` from `st1.heap`
        have hroots_ne : st1.heap.roots ≠ [] := by
          intro hnil; exact hempty ((KnownFibHeap.isEmpty_roots st1.heap).trans (List.isEmpty_iff.mpr hnil))
        have hsize_le : st1.heap.size ≤ minCap Q.H.n B := by
          have hk := fibHeap_size_le_of_nodup st1.heap hscan1.vals_nodup
          cases B with
          | none => exact hk
          | some b =>
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, exceedsLimit, decide_eq_true_eq, not_lt] at hlarge
            exact le_min hk hlarge
        obtain ⟨kMin, v, h2, hext_eq, hh2_v, hh2_sz, hperm_ext, hkMin_le, hext_amort⟩ :=
          KnownFibHeap.extractMin_spec st1.heap hroots_ne
        have hv_mem : (kMin, v) ∈ st1.heap.entries := hperm_ext.mem_iff.mpr (by simp)
        obtain ⟨eMin, hbe_v, hkMin_eq⟩ := (hscan1.entries_iff kMin v).mp hv_mem
        obtain ⟨hv_ng, xMin, hxMin_g, hstep_Min⟩ := hscan1.best_valid v eMin hbe_v
        -- Cut property: `Q.origEdge eMin ∈ canonicalMST`
        have heMin_mst : Q.origEdge eMin ∈ (canonicalMST G hconnG hnG).edges := by
          let U := growthSet vis1 g
          have hcross : CrossesCut Q.H U eMin :=
            crossesCut_of_edgeStep hstep_Min (Or.inl ⟨by simp [U, growthSet, hxMin_g], by simp [U, growthSet, hv_ng]⟩)
          apply Q.cut_lifts hconnG hnG U eMin hcross
          intro f hf
          rcases hf with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
          · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, U, growthSet, Finset.mem_filter, Finset.mem_univ, true_and] at hfu hfv
            obtain ⟨ef, hbef, hlef⟩ := hscan1_covered (Q.H.u f) (Q.H.v f) f hfu hfv (Or.inl ⟨rfl, rfl⟩)
            have hmemf : (Q.edgeKey ef, Q.H.v f) ∈ st1.heap.entries :=
              (hscan1.entries_iff _ _).mpr ⟨ef, hbef, rfl⟩
            have hminf : kMin ≤ Q.edgeKey ef := hkMin_le _ hmemf
            rw [hkMin_eq] at hminf
            exact le_trans hminf hlef
          · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, U, growthSet, Finset.mem_filter, Finset.mem_univ, true_and] at hfu hfv
            obtain ⟨ef, hbef, hlef⟩ := hscan1_covered (Q.H.v f) (Q.H.u f) f hfv hfu (Or.inr ⟨rfl, rfl⟩)
            have hmemf : (Q.edgeKey ef, Q.H.u f) ∈ st1.heap.entries :=
              (hscan1.entries_iff _ _).mpr ⟨ef, hbef, rfl⟩
            have hminf : kMin ≤ Q.edgeKey ef := hkMin_le _ hmemf
            rw [hkMin_eq] at hminf
            exact le_trans hminf hlef
        -- No duplicate edge selection: `eMin ∉ sel`
        have heMin_not_sel : eMin ∉ sel := by
          intro hmem
          have hxMin_fresh : vis0 xMin = none := by
            by_cases hxu : xMin = u
            · subst hxu
              by_contra hne
              have hs : (vis0 xMin).isSome := Option.ne_none_iff_isSome.mp hne
              have := hpres0 xMin hs; rw [hu_none] at this; exact hne this.symm
            · rw [Hvis1_ne xMin hxu] at hxMin_g; exact hfresh0 xMin hxMin_g
          rcases hvis1_ends_strong eMin hmem with ⟨hu0, hv0⟩ | ⟨hug, hvg⟩
          · rcases hstep_Min with ⟨hu1, _⟩ | ⟨_, hv1⟩
            · rw [hu1, hxMin_fresh] at hu0; simp at hu0
            · rw [hv1, hxMin_fresh] at hv0; simp at hv0
          · rcases hstep_Min with ⟨_, hv1⟩ | ⟨hu1, _⟩
            · rw [hv1] at hvg; exact hv_ng hvg
            · rw [hu1] at hug; exact hv_ng hug
        have hreach_v : ReachableIn Q.H (eMin :: sel).toFinset u₀ v := by
          have h1 : ReachableIn Q.H (eMin :: sel).toFinset u₀ xMin :=
            reachableIn_mono (by intro a ha; simp [ha]) (hvis1_reach xMin hxMin_g)
          exact reachableIn_trans h1 (reachableIn_of_edge (by simp) hstep_Min)
        have hlog_mono : 1 + Nat.clog 2 (st1.heap.size + 1) ≤ 1 + Nat.clog 2 (minCap Q.H.n B + 1) := by
          have := Nat.clog_mono_right 2 (Nat.add_le_add_right hsize_le 1); omega
        have hc_cb : edgeKeyCmp.costBound = 3 := rfl
        have hext_amort' : (st1.heap.extractMin).cost +
            FibHeap.potWeight edgeKeyCmp * h2.potential ≤
            FibHeap.potWeight edgeKeyCmp * st1.heap.potential +
            51 * (1 + Nat.clog 2 (minCap Q.H.n B + 1)) := by
          rw [hc_cb] at hext_amort; nlinarith
        -- Subcase 3a: `v` was already visited by an earlier growth (`(vis1 v).isSome = true`)
        have hlarge_u : ¬ exceedsLimit B (scanIncEdges Q g (Function.update visited u (some g)) u (Q.H.adj u) st).val.heap.size = true := hlarge
        have hext_u : (scanIncEdges Q g (Function.update visited u (some g)) u (Q.H.adj u) st).val.heap.extractMin =
            st1.heap.extractMin := rfl
        have hbe_u' : (scanIncEdges Q g (Function.update visited u (some g)) u (Q.H.adj u) st).val.bestEdge v = some eMin := hbe_v
        by_cases hhit : (vis1 v).isSome = true
        · have hhit_u : (Function.update visited u (some g) v).isSome = true := hhit
          have hres_val : (runGrowthLoop Q B g (fuel + 1) u visited st sel).val =
              ⟨vis1, eMin :: sel, .mergedEarlier, some v⟩ := by
            unfold runGrowthLoop
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val']
            rw [if_neg hempty_u, if_neg hlarge_u]
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val', hext_u, hext_eq, hbe_u']
            rw [if_pos hhit_u]; rfl
          have hres_cost : (runGrowthLoop Q B g (fuel + 1) u visited st sel).cost =
              1 + (scanIncEdges Q g vis1 u (Q.H.adj u) st).cost + 3 +
              (st1.heap.extractMin).cost + 4 := by
            unfold runGrowthLoop
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost]
            rw [if_neg hempty_u, if_neg hlarge_u]
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_cost', Comp.bind_val', hext_u, hext_eq, Comp.emitN_cost]
            rw [if_pos hhit_u]
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.pure_cost]
            dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1]; omega
          dsimp only
          rw [hres_val, hres_cost]
          have hv_vis0 : (vis0 v).isSome := by
            by_contra hnot
            have hvn : vis0 v = none := Option.not_isSome_iff_eq_none.mp hnot
            have hvu : v ≠ u := fun h => hv_ng (h ▸ Hvis1_u)
            rw [Hvis1_ne v hvu] at hhit hv_ng
            have hneq : visited v ≠ vis0 v := by rw [hvn]; exact Option.isSome_iff_ne_none.mp hhit
            exact hv_ng (hdiff0 v hneq)
          refine ⟨fun x hx => Hvis1_ne x (fun h => by rw [h, hu_none] at hx; simp at hx),
            fun x hx => by
              by_cases hxu : x = u
              · subst hxu; exact ⟨Hvis1_u, hu_none⟩
              · exact absurd (Hvis1_ne x hxu) hx,
            Hvis1_u, fun e he => List.mem_cons_of_mem _ he,
            fun e he => by
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at he
              rcases he with rfl | he; exact heMin_mst; exact hmst e he,
            List.nodup_cons.mpr ⟨heMin_not_sel, hnd⟩,
            fun e he => by
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at he
              rcases he with rfl | he
              · rcases hstep_Min with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
                · exact ⟨by change (vis1 (Q.H.u e)).isSome = true; rw [hu1, hxMin_g]; rfl,
                         by rw [hv1]; exact hhit⟩
                · exact ⟨by rw [hu1]; exact hhit,
                         by change (vis1 (Q.H.v e)).isSome = true; rw [hv1, hxMin_g]; rfl⟩
              · exact hvis1_ends e he,
            fun x hx => reachableIn_mono (by intro a ha; simp [ha]) (hvis1_reach x hx),
            ⟨v, rfl, hv_vis0, hreach_v⟩,
            (fun _ h => by cases h), ?_⟩
          rw [hnewS_single]; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Finset.sum_singleton, Finset.card_singleton, mul_one]
          have hpot_nn : 0 ≤ FibHeap.potWeight edgeKeyCmp * h2.potential := Nat.zero_le _
          dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1] at hscan_cost ⊢
          omega
        · -- Subcase 3b: `v` is unvisited (`vis1 v = none`); continue growth at `v`!
          have hv_none : vis1 v = none := Option.not_isSome_iff_eq_none.mp hhit
          have hhit_u : ¬ (Function.update visited u (some g) v).isSome = true := hhit
          let be2 := st1.bestEdge.set v none
          have hres_val : (runGrowthLoop Q B g (fuel + 1) u visited st sel).val =
              (runGrowthLoop Q B g fuel v vis1 ⟨h2, be2⟩ (eMin :: sel)).val := by
            conv_lhs => unfold runGrowthLoop
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val']
            rw [if_neg hempty_u, if_neg hlarge_u]
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val', hext_u, hext_eq, hbe_u']
            rw [if_neg hhit_u]
          have hres_cost : (runGrowthLoop Q B g (fuel + 1) u visited st sel).cost =
              1 + (scanIncEdges Q g vis1 u (Q.H.adj u) st).cost + 3 +
              (st1.heap.extractMin).cost + 4 +
              (runGrowthLoop Q B g fuel v vis1 ⟨h2, be2⟩ (eMin :: sel)).cost := by
            conv_lhs => unfold runGrowthLoop
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost]
            rw [if_neg hempty_u, if_neg hlarge_u]
            simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_cost', hext_u, hext_eq, hbe_u', Comp.emitN_cost]
            rw [if_neg hhit_u]
            dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1, st1, be2]
            omega
          dsimp only
          rw [hres_val, hres_cost]
          have hh2_nodup : (h2.entries.map Prod.snd).Nodup := by
            have hp := hperm_ext.map Prod.snd
            exact (List.nodup_cons.mp (hp.nodup_iff.mp hscan1.vals_nodup)).2
          have hv_not_h2 : ∀ k0, (k0, v) ∉ h2.entries := by
            intro k0 hm
            have hp := hperm_ext.map Prod.snd
            have hvn := (List.nodup_cons.mp (hp.nodup_iff.mp hscan1.vals_nodup)).1
            exact hvn (List.mem_map.mpr ⟨(k0, v), hm, rfl⟩)
          have hh2_iff : ∀ k w, (k, w) ∈ h2.entries ↔ ∃ e, be2 w = some e ∧ k = Q.edgeKey e := by
            intro k w
            by_cases hwv : w = v
            · subst hwv; simp [be2, hv_not_h2 k]
            · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, be2, Function.update_of_ne hwv]
              rw [← hscan1.entries_iff k w, hperm_ext.mem_iff, List.mem_cons]
              constructor
              · intro hm; right; exact hm
              · rintro (heq | hm)
                · cases heq; exact absurd rfl hwv
                · exact hm
          have hih := ih v vis1 ⟨h2, be2⟩ (eMin :: sel) (by omega) hv_none
            (fun x hx => by
              have hxu : x ≠ u := fun h => by
                have := hpres0 x hx; rw [h, hu_none] at this; rw [h, ← this] at hx; simp at hx
              rw [Hvis1_ne x hxu]; exact hpres0 x hx)
            (fun x hx => by
              by_cases hxu : x = u
              · subst hxu
                by_contra hne
                have hs := Option.ne_none_iff_isSome.mp hne
                have := hpres0 x hs; rw [hu_none] at this; exact hne this.symm
              · rw [Hvis1_ne x hxu] at hx; exact hfresh0 x hx)
            (fun x hx => by
              by_cases hxu : x = u
              · subst hxu; exact Hvis1_u
              · rw [Hvis1_ne x hxu] at hx ⊢; exact hdiff0 x hx)
            (fun x hx => reachableIn_mono (by intro a ha; simp [ha]) (hvis1_reach x hx))
            hreach_v
            (fun e he => by
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at he
              rcases he with rfl | he; exact heMin_mst; exact hmst e he)
            (List.nodup_cons.mpr ⟨heMin_not_sel, hnd⟩)
            (fun e he => by
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at he
              rcases he with rfl | he
              · right
                rcases hstep_Min with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
                · exact ⟨Or.inl (by rw [hu1, hxMin_g]), Or.inr hv1⟩
                · exact ⟨Or.inr hu1, Or.inl (by rw [hv1, hxMin_g])⟩
              · rcases hvis1_ends_strong e he with h0 | ⟨hug, hvg⟩
                · exact Or.inl h0
                · exact Or.inr ⟨Or.inl hug, Or.inl hvg⟩)
            hh2_v hh2_nodup hh2_iff (by simp [be2])
            (fun w e hbe => by
              by_cases hwv : w = v
              · subst hwv; simp [be2] at hbe
              · simp [be2, Function.update_of_ne hwv] at hbe
                exact hscan1.best_valid w e hbe)
            (fun w e hbe x f hx hst => by
              by_cases hwv : w = v
              · subst hwv; simp [be2] at hbe
              · simp [be2, Function.update_of_ne hwv] at hbe
                exact hscan1_best_le w e hbe x f hx hst)
            (fun x w f hx hw hwv hst => by
              obtain ⟨e0, he0, hle0⟩ := hscan1_covered x w f hx hw hst
              exact ⟨e0, by simp [be2, Function.update_of_ne hwv, he0], hle0⟩)
          obtain ⟨hpres2, hdiff2, hres_v, hsel_sub, hsel_mst, hsel_nd, hsel_ends,
            hreach2, hexit2, hnone2, hcost2⟩ := hih
          set res := (runGrowthLoop Q B g fuel v vis1 ⟨h2, be2⟩ (eMin :: sel)).val
          let newS2 := Finset.univ.filter fun x => res.visited x = some g ∧ vis1 x = none
          let newS1 := Finset.univ.filter fun x => res.visited x = some g ∧ visited x = none
          have hu_not_newS2 : u ∉ newS2 := by simp [newS2, Hvis1_u]
          have hnewS_eq : newS1 = insert u newS2 := by
            ext x; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, newS1, newS2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hxu : x = u
            · subst hxu
              have hru : res.visited x = some g := by
                have := hpres2 x (by rw [Hvis1_u]; rfl); rw [Hvis1_u] at this; exact this
              simp [hru, hu_none]
            · simp [Hvis1_ne x hxu, hxu]
          refine ⟨fun x hx => by
              have hxu : x ≠ u := fun h => by rw [h, hu_none] at hx; simp at hx
              have h1 : vis1 x = visited x := Hvis1_ne x hxu
              rw [← h1] at hx ⊢
              exact hpres2 x hx,
            fun x hx => by
              by_cases hxu : x = u
              · subst hxu
                have hru : res.visited x = some g := by
                  have := hpres2 x (by rw [Hvis1_u]; rfl); rw [Hvis1_u] at this; exact this
                exact ⟨hru, hu_none⟩
              · rw [← Hvis1_ne x hxu] at hx
                obtain ⟨h1, h2⟩ := hdiff2 x hx
                exact ⟨h1, by rw [← Hvis1_ne x hxu]; exact h2⟩,
            by have := hpres2 u (by rw [Hvis1_u]; rfl); rw [Hvis1_u] at this; exact this,
            fun e he => hsel_sub e (List.mem_cons_of_mem _ he),
            hsel_mst, hsel_nd, hsel_ends, hreach2, hexit2, hnone2, ?_⟩
          have hsum_eq : (∑ x ∈ newS1, (Q.H.adj x).length) =
              (Q.H.adj u).length + ∑ x ∈ newS2, (Q.H.adj x).length := by
            rw [hnewS_eq, Finset.sum_insert hu_not_newS2]
          have hcard_eq : newS1.card = 1 + newS2.card := by
            rw [hnewS_eq, Finset.card_insert_of_notMem hu_not_newS2]; omega
          change 1 + (scanIncEdges Q g vis1 u (Q.H.adj u) st).cost + 3 +
            (st1.heap.extractMin).cost + 4 +
            (runGrowthLoop Q B g fuel v vis1 ⟨h2, be2⟩ (eMin :: sel)).cost ≤
            FibHeap.potWeight edgeKeyCmp * st.heap.potential +
            60 * (∑ x ∈ newS1, (Q.H.adj x).length) +
            70 * newS1.card * (1 + Nat.clog 2 (minCap Q.H.n B + 1))
          dsimp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.emit_cost, Comp.emit_val, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, vis1] at hscan_cost ⊢
          rw [hsum_eq, hcard_eq]
          nlinarith

noncomputable def buildGrowthState (H : Multigraph) : Comp (GrowthState H) :=
  let heap :=Comp.emitN .arrayWrite 2 (KnownFibHeap.empty : KnownFibHeap H.n)
  let array :=(KnownInitializableArray.create : Comp (KnownInitializableArray H.n H.m))
  ⟨⟨heap.val,array.val⟩,heap.trace++array.trace⟩

@[simp] theorem buildGrowthState_val (H : Multigraph) :
    (buildGrowthState H).val=⟨KnownFibHeap.empty,KnownInitializableArray.empty⟩ :=rfl
@[simp] theorem buildGrowthState_cost (H : Multigraph) : (buildGrowthState H).cost=3 :=by
  unfold buildGrowthState
  simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, Comp.cost,List.length_append]
  change 2+(KnownInitializableArray.create : Comp (KnownInitializableArray H.n H.m)).cost=3
  rw [KnownInitializableArray.create_cost]

/-- Outer loop of Algorithm 1: iterates over candidate start vertices `us`, launching
a fresh bounded Prim growth from each still-unvisited vertex. -/
noncomputable def growthPassLoop {G : Multigraph} (Q : QuotientGraph G) (B : Option ℕ) :
    List (Fin Q.H.n) → ℕ → (Fin Q.H.n → Option ℕ) → List (Fin Q.H.m) →
    Comp ((Fin Q.H.n → Option ℕ) × List (Fin Q.H.m))
  | [], _, visited, sel => Comp.pure (visited, sel)
  | u :: us, nextG, visited, sel =>
    Comp.bind (Comp.emit .arrayRead (visited u).isSome) fun seen =>
      if seen then
        growthPassLoop Q B us nextG visited sel
      else
        Comp.bind (buildGrowthState Q.H) fun initial =>
        Comp.bind (runGrowthLoop Q B nextG Q.H.n u visited initial sel) fun gr =>
          growthPassLoop Q B us (nextG + 1) gr.visited gr.selected

/-- Witness for terminal growths (those exiting with an empty heap or a large heap)
used to prove the component bound `1 + 2 * l' / B` in Lemma 3.4. -/
private structure PassInv {G : Multigraph} (Q : QuotientGraph G)
    (hconnG : ∀ x y : Fin G.n, G.Reachable x y) (hnG : 1 ≤ G.n) (B : Option ℕ)
    (nextG : ℕ) (visited : Fin Q.H.n → Option ℕ) (sel : List (Fin Q.H.m)) : Prop where
  ids_lt : ∀ x g, visited x = some g → g < nextG
  sel_mst : ∀ e ∈ sel, Q.origEdge e ∈ (canonicalMST G hconnG hnG).edges
  sel_nodup : sel.Nodup
  sel_ends : ∀ e ∈ sel, (visited (Q.H.u e)).isSome ∧ (visited (Q.H.v e)).isSome
  terminals_exist : ∃ (terms : List (Fin Q.H.n × Finset (Fin Q.H.n) × Bool)),
    (∀ t ∈ terms, ∀ x ∈ t.2.1, (visited x).isSome) ∧
    (terms.map fun t => t.2.1).Pairwise Disjoint ∧
    (∀ x, (visited x).isSome → ∃ t ∈ terms, ReachableIn Q.H sel.toFinset t.1 x) ∧
    (∀ t ∈ terms, t.2.2 = true → ∀ b, B = some b → b < (cutEdges Q.H t.2.1).card) ∧
    (∀ t ∈ terms, t.2.2 = false → ∀ x : Fin Q.H.n, (visited x).isSome ∧ ReachableIn Q.H sel.toFinset t.1 x) ∧
    (terms.filter fun t => t.2.2 == false).length ≤ 1 ∧
    (B = none → ∀ t ∈ terms, t.2.2 = false)

private theorem growthPassLoop_spec {G : Multigraph} (Q : QuotientGraph G)
    (hconnG : ∀ x y : Fin G.n, G.Reachable x y) (hnG : 1 ≤ G.n) (B : Option ℕ) :
    ∀ (us : List (Fin Q.H.n)) (nextG : ℕ) (visited : Fin Q.H.n → Option ℕ) (sel : List (Fin Q.H.m)),
      PassInv Q hconnG hnG B nextG visited sel →
      let res := growthPassLoop Q B us nextG visited sel
      let newlyVis := Finset.univ.filter fun x => (res.val.1 x).isSome ∧ visited x = none
      (∀ x, (visited x).isSome → res.val.1 x = visited x) ∧
      (∀ u ∈ us, (res.val.1 u).isSome) ∧
      PassInv Q hconnG hnG B (nextG + us.length) res.val.1 res.val.2 ∧
      res.cost ≤ 4*us.length +
        60 * (∑ x ∈ newlyVis, (Q.H.adj x).length) +
        70 * newlyVis.card * (1 + Nat.clog 2 (minCap Q.H.n B + 1)) := by
  intro us
  induction us with
  | nil =>
    intro nextG visited sel hinv
    refine ⟨fun _ _ => rfl, fun _ h => by simp at h, by simpa [growthPassLoop] using hinv, ?_⟩
    simp [growthPassLoop]
  | cons u us ih =>
    intro nextG visited sel hinv
    unfold growthPassLoop
    simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
    by_cases hseen : (visited u).isSome = true
    · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, hseen, ↓reduceIte]
      obtain ⟨hpres, hus, hinv', hcost⟩ := ih nextG visited sel hinv
      refine ⟨hpres, fun x hx => ?_, ?_, by omega⟩
      · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [hpres x hseen]; exact hseen
        · exact hus x hx
      · exact
          { ids_lt := fun x g hx => by have := hinv'.ids_lt x g hx; omega
            sel_mst := hinv'.sel_mst
            sel_nodup := hinv'.sel_nodup
            sel_ends := hinv'.sel_ends
            terminals_exist := hinv'.terminals_exist }
    · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, hseen, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost']
      have hu_none : visited u = none := Option.not_isSome_iff_eq_none.mp hseen
      have hfresh : ∀ x, visited x ≠ some nextG := fun x hx => by
        have := hinv.ids_lt x nextG hx; omega
      have hunvis_le : unvisitedCount visited ≤ Q.H.n := by
        unfold unvisitedCount
        calc (Finset.univ.filter fun x : Fin Q.H.n => (visited x).isNone).card
            ≤ (Finset.univ : Finset (Fin Q.H.n)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = Q.H.n := Fintype.card_fin Q.H.n
      have hgr := runGrowthLoop_spec Q hconnG hnG B nextG u visited hfresh
        Q.H.n u visited ⟨KnownFibHeap.empty, KnownInitializableArray.empty⟩ sel hunvis_le hu_none
        (fun _ _ => rfl) (fun x hx => absurd hx (hfresh x)) (fun _ h => absurd rfl h)
        (fun x hx => absurd hx (hfresh x)) (reachableIn_refl _ u)
        hinv.sel_mst hinv.sel_nodup (fun e he => Or.inl (hinv.sel_ends e he))
        KnownFibHeap.empty_valid (by simp)
        (fun k w => by simp [KnownFibHeap.empty_entries]) (by simp)
        (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
        (fun x _ _ hx => absurd hx (hfresh x))
      obtain ⟨hpres1, hdiff1, hgru, hsel_sub1, hsel_mst1, hsel_nd1, hsel_ends1,
        hreach1, hexit1, hnone1, hcost1⟩ := hgr
      set gr := (runGrowthLoop Q B nextG Q.H.n u visited ⟨KnownFibHeap.empty, KnownInitializableArray.empty⟩ sel).val
      let newS1 := Finset.univ.filter fun x => gr.visited x = some nextG ∧ visited x = none
      have hnewS1_eq : newS1 = growthSet gr.visited nextG := by
        ext x; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, newS1, growthSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact And.left
        · intro hx
          refine ⟨hx, ?_⟩
          by_contra hne
          have hs := Option.ne_none_iff_isSome.mp hne
          have hp := hpres1 x hs
          rw [hx] at hp
          exact hfresh x hp.symm
      -- Build `PassInv` after growth `nextG`:
      have hinv1 : PassInv Q hconnG hnG B (nextG + 1) gr.visited gr.selected := by
        refine ⟨?_, hsel_mst1, hsel_nd1, hsel_ends1, ?_⟩
        · intro x g hx
          by_cases heq : gr.visited x = visited x
          · rw [heq] at hx; have := hinv.ids_lt x g hx; omega
          · obtain ⟨hg, _⟩ := hdiff1 x heq
            rw [hg] at hx; cases hx; omega
        · obtain ⟨terms, ht_vis, ht_disj, ht_reach, ht_large, ht_empty, ht_cnt, ht_none⟩ :=
            hinv.terminals_exist
          have hsub_fin : sel.toFinset ⊆ gr.selected.toFinset := by
            intro e he; exact List.mem_toFinset.mpr (hsel_sub1 e (List.mem_toFinset.mp he))
          cases hex : gr.exitReason with
          | emptyHeap =>
            rw [hex] at hexit1
            refine ⟨[(u, growthSet gr.visited nextG, false)], ?_, by simp, ?_, ?_, ?_, by simp, ?_⟩
            · intro t ht x _; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_singleton] at ht; subst ht
              rw [hexit1 x]; rfl
            · intro x _; exact ⟨(u, growthSet gr.visited nextG, false), by simp, hreach1 x (hexit1 x)⟩
            · intro t ht htrue; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_singleton] at ht; subst ht; simp at htrue
            · intro t ht _ x; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_singleton] at ht; subst ht
              exact ⟨by rw [hexit1 x]; rfl, hreach1 x (hexit1 x)⟩
            · intro _ t ht; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_singleton] at ht; subst ht; rfl
          | largeHeap =>
            rw [hex] at hexit1 hnone1
            have hdisj_new : ∀ t ∈ terms, Disjoint (growthSet gr.visited nextG) t.2.1 := by
              intro t ht
              rw [Finset.disjoint_left]
              intro x hxg hxt
              have hvis_x : (visited x).isSome := ht_vis t ht x hxt
              have heq := hpres1 x hvis_x
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, growthSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxg
              rw [hxg] at heq
              exact hfresh x heq.symm
            refine ⟨(u, growthSet gr.visited nextG, true) :: terms, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro t ht x hx
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at ht
              rcases ht with rfl | ht
              · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, growthSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                rw [hx]; rfl
              · have hv := ht_vis t ht x hx; rw [hpres1 x hv]; exact hv
            · simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.map_cons, List.pairwise_cons]
              refine ⟨fun S hS => ?_, ht_disj⟩
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
              exact hdisj_new t ht
            · intro x hx
              by_cases hxg : gr.visited x = some nextG
              · exact ⟨(u, growthSet gr.visited nextG, true), by simp, hreach1 x hxg⟩
              · have heq : gr.visited x = visited x := by
                  by_contra hne; exact hxg (hdiff1 x hne).1
                rw [heq] at hx
                obtain ⟨t, ht, hrt⟩ := ht_reach x hx
                exact ⟨t, List.mem_cons_of_mem _ ht, reachableIn_mono hsub_fin hrt⟩
            · intro t ht htrue b hB
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at ht
              rcases ht with rfl | ht
              · exact hexit1 b hB
              · exact ht_large t ht htrue b hB
            · intro t ht hfalse x
              simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at ht
              rcases ht with rfl | ht
              · simp at hfalse
              · obtain ⟨hv, hr⟩ := ht_empty t ht hfalse x
                exact ⟨by rw [hpres1 x hv]; exact hv, reachableIn_mono hsub_fin hr⟩
            · simpa using ht_cnt
            · intro hB; exact absurd rfl (hnone1 hB)
          | mergedEarlier =>
            rw [hex] at hexit1
            obtain ⟨v, _, hv0, hruv⟩ := hexit1
            obtain ⟨tv, htv_mem, hrtv⟩ := ht_reach v hv0
            refine ⟨terms, ?_, ht_disj, ?_, ht_large, ?_, ht_cnt, ht_none⟩
            · intro t ht x hx
              have hv := ht_vis t ht x hx; rw [hpres1 x hv]; exact hv
            · intro x hx
              by_cases hxg : gr.visited x = some nextG
              · refine ⟨tv, htv_mem, ?_⟩
                exact reachableIn_trans (reachableIn_mono hsub_fin hrtv)
                  (reachableIn_trans (reachableIn_symm hruv) (hreach1 x hxg))
              · have heq : gr.visited x = visited x := by
                  by_contra hne; exact hxg (hdiff1 x hne).1
                rw [heq] at hx
                obtain ⟨t, ht, hrt⟩ := ht_reach x hx
                exact ⟨t, ht, reachableIn_mono hsub_fin hrt⟩
            · intro t ht hfalse x
              obtain ⟨hv, hr⟩ := ht_empty t ht hfalse x
              exact ⟨by rw [hpres1 x hv]; exact hv, reachableIn_mono hsub_fin hr⟩
      obtain ⟨hpres2, hus2, hinv2, hcost2⟩ := ih (nextG + 1) gr.visited gr.selected hinv1
      set res := (growthPassLoop Q B us (nextG + 1) gr.visited gr.selected).val
      let newlyVis2 := Finset.univ.filter fun x => (res.1 x).isSome ∧ gr.visited x = none
      let newlyVisAll := Finset.univ.filter fun x => (res.1 x).isSome ∧ visited x = none
      have hdisj_new : Disjoint newS1 newlyVis2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, newS1, newlyVis2, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        rw [hx1.1] at hx2; cases hx2.2
      have hunion_new : newlyVisAll = newS1 ∪ newlyVis2 := by
        ext x; simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, newlyVisAll, newS1, newlyVis2, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hr, hv0⟩
          by_cases hg1 : gr.visited x = none
          · exact Or.inr ⟨hr, hg1⟩
          · have hdiff : gr.visited x ≠ visited x := by rw [hv0]; exact hg1
            exact Or.inl ⟨(hdiff1 x hdiff).1, hv0⟩
        · rintro (⟨hg1, hv0⟩ | ⟨hr, hg1⟩)
          · have h1 : (gr.visited x).isSome := by rw [hg1]; rfl
            exact ⟨by rw [hpres2 x h1]; exact h1, hv0⟩
          · refine ⟨hr, ?_⟩
            by_contra hne
            have hs := Option.ne_none_iff_isSome.mp hne
            have hp := hpres1 x hs
            rw [hg1] at hp; exact hne hp.symm
      refine ⟨fun x hx => by
          have h1 := hpres1 x hx
          have h2 := hpres2 x (by rw [h1]; exact hx)
          exact h2.trans h1,
        fun x hx => by
          simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, List.mem_cons] at hx
          rcases hx with rfl | hx
          · have h1 : (gr.visited x).isSome := by rw [hgru]; rfl
            rw [hpres2 x h1]; exact h1
          · exact hus2 x hx,
        { ids_lt := fun x g hx => by have := hinv2.ids_lt x g hx; omega
          sel_mst := hinv2.sel_mst
          sel_nodup := hinv2.sel_nodup
          sel_ends := hinv2.sel_ends
          terminals_exist := hinv2.terminals_exist }, ?_⟩
      have hsum_new : (∑ x ∈ newlyVisAll, (Q.H.adj x).length) =
          (∑ x ∈ newS1, (Q.H.adj x).length) + (∑ x ∈ newlyVis2, (Q.H.adj x).length) := by
        rw [hunion_new, Finset.sum_union hdisj_new]
      have hcard_new : newlyVisAll.card = newS1.card + newlyVis2.card := by
        rw [hunion_new, Finset.card_union_of_disjoint hdisj_new]
      simp only [readGrowthOtherEnd_val, readGrowthOtherEnd_cost, readGrowthEdgeKey_val, readGrowthEdgeKey_cost,
      dispatchGrowthStatus_val, dispatchGrowthStatus_cost, decide_eq_true_eq, buildGrowthState_val, buildGrowthState_cost, KnownInitializableArray.read_val, KnownInitializableArray.write_val,
        KnownInitializableArray.read_cost, KnownInitializableArray.write_cost, KnownInitializableArray.get_set, KnownFibHeap.empty_potential, Nat.mul_zero, zero_add] at hcost1
      rw [hsum_new, hcard_new]
      change 1 + (3 + ((runGrowthLoop Q B nextG Q.H.n u visited ⟨KnownFibHeap.empty, KnownInitializableArray.empty⟩ sel).cost +
        (growthPassLoop Q B us (nextG + 1) gr.visited gr.selected).cost)) ≤ _
      nlinarith

/-- **Algorithm 1 (`GrowthPass`)**: performs one bounded spanning-tree growth pass
on quotient `Q` with heap limit `B` (`none` means `+∞`), returning the retained
edge list `F` (with no duplicates) and the contracted loop-free quotient graph. -/
noncomputable def growthPass {G : Multigraph} (Q : QuotientGraph G) (B : Option ℕ) :
    Comp (List (Fin Q.H.m) × QuotientGraph G) :=
  Comp.bind (Comp.emitN .arrayWrite Q.H.n (fun _ : Fin Q.H.n => (none : Option ℕ))) fun vis0 =>
    Comp.bind (growthPassLoop Q B (List.finRange Q.H.n) 0 vis0 []) fun res =>
      Comp.bind (Q.contractFromEdges res.2) fun Q' =>
        Comp.pure (res.2, Q')

/-- **Lemma 3.4 (`lem:growth-pass`)**:
1. Every retained edge belongs to `canonicalMST G hconn hn`, with no edge selected twice.
2. If `Q.contracted ⊆ canonicalMST`, then `Q'.contracted ⊆ canonicalMST`.
3. `Q'.H.m ≤ Q.H.m`.
4. For finite `B = some b` (`1 ≤ b`), `Q'.H.n ≤ 1 + 2 * Q.H.m / b`.
5. For `B = none` (`+∞`), `Q'.H.n = 1` (single component).
6. Pass operation count is at most `160 * Q.H.m + 120 * (Q.H.n * (1 + Nat.clog 2 (minCap Q.H.n B + 1)))`. -/
theorem growthPass_spec {G : Multigraph} (Q : QuotientGraph G)
    (hconnG : ∀ x y : Fin G.n, G.Reachable x y) (hnG : 1 ≤ G.n) (B : Option ℕ) :
    let res := growthPass Q B
    let F := res.val.1
    let Q' := res.val.2
    (∀ e ∈ F, Q.origEdge e ∈ (canonicalMST G hconnG hnG).edges) ∧
    F.Nodup ∧
    Q'.contracted = Q.contracted ∪ F.toFinset.image Q.origEdge ∧
    Q'.H.m ≤ Q.H.m ∧
    (∀ b, B = some b → 1 ≤ b → Q'.H.n ≤ 1 + 2 * Q.H.m / b) ∧
    (B = none → Q'.H.n = 1) ∧
    res.cost ≤ 160 * Q.H.m + 120 * (Q.H.n * (1 + Nat.clog 2 (minCap Q.H.n B + 1))) := by
  classical
  have hinv0 : PassInv Q hconnG hnG B 0 (fun _ => none) [] :=
    { ids_lt := fun _ _ h => by cases h
      sel_mst := fun _ h => by simp at h
      sel_nodup := List.nodup_nil
      sel_ends := fun _ h => by simp at h
      terminals_exist :=
        ⟨[], fun _ h => by simp at h, List.Pairwise.nil,
         fun _ h => by simp at h, fun _ h => by simp at h,
         fun _ h => by simp at h, by simp, fun _ _ h => by simp at h⟩ }
  obtain ⟨_, hall_vis, hinv_end, hloop_cost⟩ :=
    growthPassLoop_spec Q hconnG hnG B (List.finRange Q.H.n) 0 (fun _ => none) [] hinv0
  set loopRes := (growthPassLoop Q B (List.finRange Q.H.n) 0 (fun _ => none) []).val
  obtain ⟨hQn, hQm, hQcon, hcon_cost⟩ := Q.contractFromEdges_spec loopRes.2
  have hall_vis' : ∀ x : Fin Q.H.n, (loopRes.1 x).isSome := fun x =>
    hall_vis x (List.mem_finRange x)
  obtain ⟨terms, _, ht_disj, ht_reach, ht_large, ht_empty, ht_cnt, ht_none⟩ :=
    hinv_end.terminals_exist
  -- Bound `numComponents Q.H loopRes.2.toFinset ≤ terms.length`:
  have hcomp_le_terms : numComponents Q.H loopRes.2.toFinset ≤ terms.length := by
    unfold numComponents
    have hsurj : Function.Surjective (fun i : Fin terms.length =>
        Quotient.mk (reachableSetoid Q.H loopRes.2.toFinset) (terms[i]).1) := by
      intro q
      refine Quotient.inductionOn q fun x => ?_
      obtain ⟨t, ht, hrt⟩ := ht_reach x (hall_vis' x)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ⟨⟨i, hi⟩, Quotient.sound hrt⟩
    have hle := Fintype.card_le_of_surjective _ hsurj
    simpa [Fintype.card_fin] using hle
  unfold growthPass
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost,
    Comp.pure_val, Comp.pure_cost]
  refine ⟨hinv_end.sel_mst, hinv_end.sel_nodup, hQcon, hQm, ?_, ?_, ?_⟩
  · -- Finite B component bound: `Q'.H.n ≤ 1 + 2 * Q.H.m / b`
    intro b hB hb
    rw [hQn]
    let largeTerms := terms.filter fun t => t.2.2 == true
    let emptyTerms := terms.filter fun t => t.2.2 == false
    have hsplit_len : terms.length = largeTerms.length + emptyTerms.length := by
      have hgen : ∀ (l : List (Fin Q.H.n × Finset (Fin Q.H.n) × Bool)),
          l.length = (l.filter fun t => t.2.2 == true).length +
            (l.filter fun t => t.2.2 == false).length := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          cases hb' : t.2.2 <;> simp [List.filter_cons, hb', ih] <;> omega
      exact hgen terms
    have hdisj_large : (largeTerms.map fun t => t.2.1).Pairwise Disjoint := by
      have hsub := List.Sublist.map (fun t : Fin Q.H.n × Finset (Fin Q.H.n) × Bool => t.2.1)
        (List.filter_sublist (p := fun t => t.2.2 == true) (l := terms))
      exact ht_disj.sublist hsub
    have hsum_le : (largeTerms.map fun t => (cutEdges Q.H t.2.1).card).sum ≤ 2 * Q.H.m := by
      have hmap : (largeTerms.map fun t => (cutEdges Q.H t.2.1).card) =
          ((largeTerms.map fun t => t.2.1).map fun S => (cutEdges Q.H S).card) := by
        simp [List.map_map]
      rw [hmap]
      exact sum_cutEdges_disjoint_le Q.H (largeTerms.map fun t => t.2.1) hdisj_large
    have hsum_ge : largeTerms.length * b ≤ (largeTerms.map fun t => (cutEdges Q.H t.2.1).card).sum := by
      have hall_ge : ∀ t ∈ largeTerms, b ≤ (cutEdges Q.H t.2.1).card := by
        intro t ht
        have ⟨ht_m, ht_b⟩ := List.mem_filter.mp ht
        have ht_true : t.2.2 = true := by simpa using ht_b
        exact le_of_lt (ht_large t ht_m ht_true b hB)
      have hgen : ∀ (ls : List (Fin Q.H.n × Finset (Fin Q.H.n) × Bool)),
          (∀ t ∈ ls, b ≤ (cutEdges Q.H t.2.1).card) →
          ls.length * b ≤ (ls.map fun t => (cutEdges Q.H t.2.1).card).sum := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons t ts ih =>
          intro hall
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hall t (by simp)
          have h2 := ih (fun x hx => hall x (by simp [hx]))
          nlinarith
      exact hgen largeTerms hall_ge
    have hlarge_le : largeTerms.length ≤ 2 * Q.H.m / b :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans hsum_ge hsum_le)
    have hempty_le : emptyTerms.length ≤ 1 := ht_cnt
    omega
  · -- Infinite B (`none`): `Q'.H.n = 1`
    intro hB
    rw [hQn]
    have hall_false : ∀ t ∈ terms, t.2.2 = false := ht_none hB
    have hfilt : (terms.filter fun t => t.2.2 == false) = terms := by
      rw [List.filter_eq_self]
      intro t ht; simp [hall_false t ht]
    rw [hfilt] at ht_cnt
    have hge1 : 1 ≤ numComponents Q.H loopRes.2.toFinset := by
      rw [← hQn]; exact (Q.contractFromEdges loopRes.2).val.n_pos
    omega
  · -- Pass cost bound
    have hadj_le : (∑ x ∈ Finset.univ.filter (fun x : Fin Q.H.n => (loopRes.1 x).isSome ∧ (none : Option ℕ) = none),
        (Q.H.adj x).length) ≤ 2 * Q.H.m := by
      calc ∑ x ∈ Finset.univ.filter _, (Q.H.adj x).length
          ≤ ∑ x : Fin Q.H.n, (Q.H.adj x).length :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ ≤ 2 * Q.H.m := Q.H.adj_sum_len
    have hcard_le : (Finset.univ.filter (fun x : Fin Q.H.n => (loopRes.1 x).isSome ∧ (none : Option ℕ) = none)).card ≤ Q.H.n := by
      calc (Finset.univ.filter _).card
          ≤ (Finset.univ : Finset (Fin Q.H.n)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Q.H.n := Fintype.card_fin Q.H.n
    have hselected : loopRes.2.length≤Q.H.m :=by
      have h:=hinv_end.sel_nodup.length_le_card
      simpa only [Fintype.card_fin] using h
    rw [List.length_finRange] at hloop_cost
    have h1le : 1 ≤ 1 + Nat.clog 2 (minCap Q.H.n B + 1) := by omega
    nlinarith

end GrowthPass

/-! ## Section 4: Three-Pass MST Algorithm and Cost Bound (Lemma 3.5) -/

section ThreePassMST
attribute [local irreducible] buildMSTLimits growthPass

/-- Three-pass Fredman--Tarjan MST algorithm (Lemma 3.5):
runs `growthPass` with heap limits `B₁ = max 2 (Nat.clog 2 (L k))`, `B₂ = L k`, and
`B₃ = none` (`+∞`), returning the canonical minimum spanning tree of `G`. -/
noncomputable def buildMST (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) : Comp (SpanningTree G) :=
  let Q0 := QuotientGraph.ofGraph G hconn hn
  let limits := buildMSTLimits G.n
  let B1 : ℕ := limits.val.B1
  let B2 : ℕ := limits.val.B2
  let c1 := growthPass Q0 (some B1)
  let c2 := growthPass c1.val.2 (some B2)
  let c3 := growthPass c2.val.2 none
  let Q3 := c3.val.2
  have hsub : Q3.contracted ⊆ (canonicalMST G hconn hn).edges := by
    obtain ⟨h1m, _, h1c, _, _, _, _⟩ := growthPass_spec Q0 hconn hn (some B1)
    obtain ⟨h2m, _, h2c, _, _, _, _⟩ := growthPass_spec c1.val.2 hconn hn (some B2)
    obtain ⟨h3m, _, h3c, _, _, _, _⟩ := growthPass_spec c2.val.2 hconn hn none
    have hs1 : c1.val.2.contracted ⊆ (canonicalMST G hconn hn).edges := by
      change (growthPass Q0 (some B1)).val.2.contracted ⊆ _
      rw [h1c]; intro e he
      simp only [Q0, QuotientGraph.ofGraph, Finset.empty_union, Finset.mem_image] at he
      obtain ⟨f, hf, rfl⟩ := he
      exact h1m f (List.mem_toFinset.mp hf)
    have hs2 : c2.val.2.contracted ⊆ (canonicalMST G hconn hn).edges := by
      change (growthPass c1.val.2 (some B2)).val.2.contracted ⊆ _
      rw [h2c]; intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact hs1 h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
        exact h2m f (List.mem_toFinset.mp hf)
    change (growthPass c2.val.2 none).val.2.contracted ⊆ _
    rw [h3c]; intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hs2 h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
      exact h3m f (List.mem_toFinset.mp hf)
  have hconn3 : ∀ x y : Fin G.n, ReachableIn G Q3.contracted x y := by
    obtain ⟨_, _, _, _, _, h3one, _⟩ := growthPass_spec c2.val.2 hconn hn none
    have h1 : Q3.H.n = 1 := h3one rfl
    intro x y
    rw [← Q3.proj_eq_iff]
    exact Fin.ext (by have hx := (Q3.proj x).isLt; have hy := (Q3.proj y).isLt; omega)
  have hacyc3 : IsForest G Q3.contracted := fun e he hr =>
    (canonicalMST G hconn hn).acyclic e (hsub he)
      (reachableIn_mono (Finset.erase_subset_erase e hsub) hr)
  ⟨⟨Q3.contracted, hconn3, hacyc3⟩, limits.trace ++ c1.trace ++ c2.trace ++ c3.trace⟩

/-- The tree returned by `buildMST` has the exact edge set of `canonicalMST G hconn hn`. -/
theorem buildMST_eq_canonicalMST (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) :
    (buildMST G hconn hn).val.edges = (canonicalMST G hconn hn).edges := by
  let Q0 := QuotientGraph.ofGraph G hconn hn
  let limits := buildMSTLimits G.n
  let B1 : ℕ := limits.val.B1
  let B2 : ℕ := limits.val.B2
  set r1 := (growthPass Q0 (some B1)).val
  set r2 := (growthPass r1.2 (some B2)).val
  set r3 := (growthPass r2.2 none).val
  have hsub : (buildMST G hconn hn).val.edges ⊆ (canonicalMST G hconn hn).edges := by
    obtain ⟨h1m, _, h1c, _, _, _, _⟩ := growthPass_spec Q0 hconn hn (some B1)
    obtain ⟨h2m, _, h2c, _, _, _, _⟩ := growthPass_spec r1.2 hconn hn (some B2)
    obtain ⟨h3m, _, h3c, _, _, _, _⟩ := growthPass_spec r2.2 hconn hn none
    change r3.2.contracted ⊆ (canonicalMST G hconn hn).edges
    have hs1 : r1.2.contracted ⊆ (canonicalMST G hconn hn).edges := by
      rw [h1c]; intro e he
      simp only [Q0, QuotientGraph.ofGraph, Finset.empty_union, Finset.mem_image] at he
      obtain ⟨f, hf, rfl⟩ := he; exact h1m f (List.mem_toFinset.mp hf)
    have hs2 : r2.2.contracted ⊆ (canonicalMST G hconn hn).edges := by
      rw [h2c]; intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact hs1 h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h; exact h2m f (List.mem_toFinset.mp hf)
    rw [h3c]; intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hs2 h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h; exact h3m f (List.mem_toFinset.mp hf)
  have hcard1 := (buildMST G hconn hn).val.card_edges hn
  have hcard2 := (canonicalMST G hconn hn).card_edges hn
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- **Correctness (Lemma 3.5)**: `buildMST` returns a minimum spanning tree of `G`. -/
theorem buildMST_isMST (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) : (buildMST G hconn hn).val.IsMST := by
  intro T'
  have heq : (buildMST G hconn hn).val.totalWeight = (canonicalMST G hconn hn).totalWeight := by
    simp only [SpanningTree.totalWeight, buildMST_eq_canonicalMST]
  rw [heq]
  exact canonicalMST_isMST G hconn hn T'

private theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  apply Nat.clog_le_of_le_pow
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private theorem buildMST_cost_eq (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) :
    let Q0 := QuotientGraph.ofGraph G hconn hn
    let limits := buildMSTLimits G.n
    let B1 : ℕ := limits.val.B1
    let B2 : ℕ := limits.val.B2
    let Q1 := (growthPass Q0 (some B1)).val.2
    let Q2 := (growthPass Q1 (some B2)).val.2
    (buildMST G hconn hn).cost = limits.cost +
      (growthPass Q0 (some B1)).cost +
      (growthPass Q1 (some B2)).cost +
      (growthPass Q2 none).cost := by
  simp only [buildMST, Comp.cost, List.length_append]

private theorem three_pass_arith (k l c1 c2 c3 k1 l1 k2 l2 : ℕ) (hn : 1 ≤ k)
    (hk1_le : k1 ≤ 1 + 2 * l / max 2 (Nat.clog 2 (L k)))
    (hl1_le : l1 ≤ l)
    (hk2_le : k2 ≤ 1 + 2 * l / L k)
    (hk2_le_k : k2 ≤ k)
    (hl2_le : l2 ≤ l)
    (hc1 : c1 ≤ 160 * l + 120 * (k * (1 + Nat.clog 2 (minCap k (some (max 2 (Nat.clog 2 (L k)))) + 1))))
    (hc2 : c2 ≤ 160 * l1 + 120 * (k1 * (1 + Nat.clog 2 (minCap k1 (some (L k)) + 1))))
    (hc3 : c3 ≤ 160 * l2 + 120 * (k2 * (1 + Nat.clog 2 (minCap k2 none + 1)))) :
    ((c1 + c2 + c3 : ℕ) : ℝ) ≤ 1900 * ((l : ℝ) + (k : ℝ) * tau k) := by
  set B1 : ℕ := max 2 (Nat.clog 2 (L k))
  set B2 : ℕ := L k
  have hB1_pos : 1 ≤ B1 := by dsimp [B1]; omega
  have hB2_pos : 1 ≤ B2 := L_ge_one k
  have hB2_le_k1 : B2 ≤ k + 1 := by
    dsimp [B2, L]
    apply Nat.clog_le_of_le_pow
    clear hc1 hc2 hc3 hk1_le hl1_le hk2_le hk2_le_k hl2_le hB1_pos hB2_pos B1 B2 hn
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
      have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      omega
  -- Pass 1 log bound: `1 + clog 2 (minCap k (some B1) + 1) ≤ 11 * tau k`
  have hlog1_R : ((1 + Nat.clog 2 (minCap k (some B1) + 1) : ℕ) : ℝ) ≤ 11 * tau k := by
    have hL2 : 2 ≤ Nat.clog 2 (L k + 2) := by
      have h3 : 2 < L k + 2 := by have := L_ge_one k; omega
      have : 1 < Nat.clog 2 (L k + 2) := by
        rw [Nat.lt_clog_iff_pow_lt (by norm_num)]; simpa using h3
      omega
    have hB1_le : B1 ≤ Nat.clog 2 (L k + 2) := max_le hL2 (Nat.clog_mono_right 2 (by omega))
    have hmin1 : minCap k (some B1) + 1 ≤ Nat.clog 2 (L k + 2) + 2 := by
      have : minCap k (some B1) ≤ B1 := Nat.min_le_right k B1
      omega
    have hcl1 : Nat.clog 2 (minCap k (some B1) + 1) ≤ Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) :=
      Nat.clog_mono_right 2 hmin1
    have hcl1_R : (Nat.clog 2 (minCap k (some B1) + 1) : ℝ) ≤ 10 * tau k :=
      le_trans (by exact_mod_cast hcl1) (clog_clog_L_le_tau k)
    have htau2 : (2 : ℝ) ≤ tau k := tau_ge_two k
    push_cast; linarith
  -- Pass 2 term: `k1 * (1 + clog 2 (minCap k1 (some B2) + 1)) ≤ 6 * l + 3 * k`
  have hterm2 : k1 * (1 + Nat.clog 2 (minCap k1 (some B2) + 1)) ≤ 6 * l + 3 * k := by
    have hmin2 : minCap k1 (some B2) ≤ B2 := Nat.min_le_right _ _
    have hcl2_le : Nat.clog 2 (minCap k1 (some B2) + 1) ≤ Nat.clog 2 (B2 + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hcl2_B1 : 1 + Nat.clog 2 (B2 + 1) ≤ 3 * B1 := by
      have h2B2 : B2 + 1 ≤ 2 ^ (Nat.clog 2 B2 + 1) := by
        have h1 : B2 ≤ 2 ^ Nat.clog 2 B2 := Nat.le_pow_clog (by norm_num) B2
        have h2 : 1 ≤ 2 ^ Nat.clog 2 B2 := Nat.one_le_pow _ 2 (by norm_num)
        have h3 : 2 ^ (Nat.clog 2 B2 + 1) = 2 ^ Nat.clog 2 B2 + 2 ^ Nat.clog 2 B2 := by ring
        omega
      have hcl_succ : Nat.clog 2 (B2 + 1) ≤ Nat.clog 2 B2 + 1 := Nat.clog_le_of_le_pow h2B2
      have hB1_ge : Nat.clog 2 B2 ≤ B1 := le_max_right 2 _
      omega
    have hB2_ge2 : 2 ≤ B2 := L_ge_two k hn
    have hcl_le_B2 : Nat.clog 2 (B2 + 1) ≤ B2 := by
      apply Nat.clog_le_of_le_pow
      have : ∀ m, 2 ≤ m → m + 1 ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m _ ih =>
          have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
      exact this B2 hB2_ge2
    have hcl2_k : 1 + Nat.clog 2 (B2 + 1) ≤ 3 * k := by omega
    calc k1 * (1 + Nat.clog 2 (minCap k1 (some B2) + 1))
        ≤ (1 + 2 * l / B1) * (1 + Nat.clog 2 (B2 + 1)) :=
          Nat.mul_le_mul hk1_le (by omega)
      _ = (1 + Nat.clog 2 (B2 + 1)) + (2 * l / B1) * (1 + Nat.clog 2 (B2 + 1)) := by ring
      _ ≤ 3 * k + (2 * l / B1) * (3 * B1) :=
          Nat.add_le_add hcl2_k (Nat.mul_le_mul_left _ hcl2_B1)
      _ ≤ 3 * k + 6 * l := by
          have hdiv : (2 * l / B1) * B1 ≤ 2 * l := Nat.div_mul_le_self (2 * l) B1
          have : (2 * l / B1) * (3 * B1) = 3 * ((2 * l / B1) * B1) := by ring
          omega
      _ = 6 * l + 3 * k := by omega
  -- Pass 3 term: `k2 * (1 + clog 2 (minCap k2 none + 1)) ≤ 4 * l + 3 * k`
  have hterm3 : k2 * (1 + Nat.clog 2 (minCap k2 none + 1)) ≤ 4 * l + 3 * k := by
    have hcl3_le : Nat.clog 2 (minCap k2 none + 1) ≤ B2 := by
      dsimp [minCap, B2, L]
      exact Nat.clog_mono_right 2 (by omega)
    calc k2 * (1 + Nat.clog 2 (minCap k2 none + 1))
        ≤ (1 + 2 * l / B2) * (1 + B2) :=
          Nat.mul_le_mul hk2_le (by omega)
      _ = (1 + B2) + (2 * l / B2) * (1 + B2) := by ring
      _ ≤ 3 * k + (2 * l / B2) * (2 * B2) :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 3 * k + 4 * l := by
          have hdiv : (2 * l / B2) * B2 ≤ 2 * l := Nat.div_mul_le_self (2 * l) B2
          have : (2 * l / B2) * (2 * B2) = 2 * ((2 * l / B2) * B2) := by ring
          omega
      _ = 4 * l + 3 * k := by omega
  have hc1_R : (c1 : ℝ) ≤ 160 * (l : ℝ) + 1320 * (k : ℝ) * tau k := by
    have h1 : (c1 : ℝ) ≤ 160 * (l : ℝ) + 120 * ((k : ℝ) * ((1 + Nat.clog 2 (minCap k (some B1) + 1) : ℕ) : ℝ)) := by
      exact_mod_cast hc1
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hc2_R : (c2 : ℝ) ≤ 880 * (l : ℝ) + 360 * (k : ℝ) := by
    have h2 : c2 ≤ 880*l+360*k :=by omega
    exact_mod_cast h2
  have hc3_R : (c3 : ℝ) ≤ 640 * (l : ℝ) + 360 * (k : ℝ) := by
    have h3 : c3 ≤ 640*l+360*k :=by omega
    exact_mod_cast h3
  have htau2 : (2 : ℝ) ≤ tau k := tau_ge_two k
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  push_cast
  nlinarith

set_option maxHeartbeats 2400000 in
/-- **Running time (Lemma 3.5)**: `buildMST` runs in deterministic time
`O(G.m + G.n * tau G.n)` with explicit absolute constant `2000`. -/
theorem buildMST_cost (G : Multigraph) (hconn : ∀ x y : Fin G.n, G.Reachable x y)
    (hn : 1 ≤ G.n) :
    ((buildMST G hconn hn).cost : ℝ) ≤ 2000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  let Q0 := QuotientGraph.ofGraph G hconn hn
  let limits := buildMSTLimits G.n
  let B1 : ℕ := limits.val.B1
  let B2 : ℕ := limits.val.B2
  let Q1 := (growthPass Q0 (some B1)).val.2
  let Q2 := (growthPass Q1 (some B2)).val.2
  obtain ⟨_, _, _, hm1, hk1_fn, _, hc1⟩ := growthPass_spec Q0 hconn hn (some B1)
  obtain ⟨_, _, _, hm2, hk2_fn, _, hc2⟩ := growthPass_spec Q1 hconn hn (some B2)
  obtain ⟨_, _, _, _, _, _, hc3⟩ := growthPass_spec Q2 hconn hn none
  have hB1_eq : B1=max 2 (Nat.clog 2 (L G.n)) :=limits.val.B1_eq
  have hB2_eq : B2=L G.n :=limits.val.B2_eq
  have hB1_pos : 1≤B1 :=by rw [hB1_eq];omega
  have hB2_pos : 1≤B2 :=by rw [hB2_eq];exact L_ge_one G.n
  have hk1_le : Q1.H.n ≤ 1 + 2 * G.m / B1 := hk1_fn B1 rfl hB1_pos
  have hl1_le : Q1.H.m ≤ G.m := hm1
  have hk2_le : Q2.H.n ≤ 1 + 2 * G.m / B2 :=
    le_trans (hk2_fn B2 rfl hB2_pos)
      (Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left 2 hl1_le)) 1)
  have hk2_le_k : Q2.H.n ≤ G.n := by
    have hcard := Fintype.card_le_of_surjective Q2.proj Q2.proj_surj
    simpa [Fintype.card_fin] using hcard
  have hl2_le : Q2.H.m ≤ G.m := le_trans hm2 hl1_le
  have href : (((growthPass Q0 (some B1)).cost+(growthPass Q1 (some B2)).cost+
      (growthPass Q2 none).cost : ℕ) : ℝ)≤1900*((G.m : ℝ)+(G.n : ℝ)*tau G.n) :=by
    apply three_pass_arith G.n G.m
      (growthPass Q0 (some B1)).cost (growthPass Q1 (some B2)).cost (growthPass Q2 none).cost
      Q1.H.n Q1.H.m Q2.H.n Q2.H.m hn
    · simpa only [←hB1_eq] using hk1_le
    · exact hl1_le
    · simpa only [←hB2_eq] using hk2_le
    · exact hk2_le_k
    · exact hl2_le
    · simpa only [Q0,QuotientGraph.ofGraph,←hB1_eq] using hc1
    · simpa only [←hB2_eq] using hc2
    · exact hc3
  have hsetup : (limits.cost : ℝ)≤40*(G.n : ℝ) :=by
    exact_mod_cast buildMSTLimits_cost_linear G.n hn
  have htime : 2*(G.n : ℝ)≤(G.n : ℝ)*tau G.n :=by
    simpa only [mul_comm (G.n : ℝ) 2] using
      mul_le_mul_of_nonneg_left (tau_ge_two G.n) (Nat.cast_nonneg (α:=ℝ) G.n)
  rw [buildMST_cost_eq G hconn hn]
  push_cast at href ⊢
  nlinarith only [href,hsetup,htime,Nat.cast_nonneg (α:=ℝ) G.m]

end ThreePassMST

/-- Public erased facade for reusing the established cut/frontier invariant
with a separately instrumented physical incidence traversal. -/
theorem scanIncEdges_invariant {G : Multigraph} (Q : QuotientGraph G) (g : ℕ)
    (visited : Fin Q.H.n→Option ℕ) (u : Fin Q.H.n) (atGrowth : visited u=some g)
    (edges done : List (Fin Q.H.m)) (state : GrowthState Q.H)
    (incident : ∀e∈edges,Q.H.u e=u ∨ Q.H.v e=u)
    (invariant : ScanInv Q g visited u done state) :
    ScanInv Q g visited u (edges++done) (scanIncEdges Q g visited u edges state).val :=
  (scanIncEdges_spec Q g visited u atGrowth edges done state incident invariant).1

end SSSP.Primitives
