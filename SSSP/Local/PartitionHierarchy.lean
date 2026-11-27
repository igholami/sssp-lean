import SSSP.Local.CapLocalHierarchy

/-! # Definition 5.12 (`PartitionHierarchy`) and the output of Lemma 5.15. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation

/-! ## Section 3: Definition 5.12 (`PartitionHierarchy`) -/

/-- **Definition 5.12 (`def:partition`)**: A partition hierarchy on a state graph `D`:
a rooted forest whose leaves partition `Fin D.N` into singletons and disjoint replaceable atoms,
with each replaceable atom having cutoff `≤` its parent's height (when it has a parent) and
satisfying Definition 4.1 on parts. -/
structure PartitionHierarchy {phys : Multigraph} (D : StateGraph phys) where
  /-- Number of parts in the partition of `Fin D.N`. -/
  numParts : ℕ
  /-- Part containing each state of `D`. -/
  partOf : Fin D.N → Fin numParts
  partOf_surj : Function.Surjective partOf
  /-- Whether part `p` is a replaceable atom (`true`) or a singleton (`false`). -/
  isAtom : Fin numParts → Bool
  singleton_unique : ∀ p : Fin numParts, isAtom p = false →
    ∀ x y : Fin D.N, partOf x = p → partOf y = p → x = y
  /-- Cutoff `c_p > 0` for each replaceable atom part `p`. -/
  atomCutoff : (p : Fin numParts) → isAtom p = true → ℝ
  /-- Replaceable atom structure on each atom part `p`. -/
  atom : (p : Fin numParts) → (hp : isAtom p = true) → ReplaceableAtom phys (atomCutoff p hp)
  /-- Bijection between states of `D` in part `p` and vertices of `(atom p hp).graph`. -/
  atomEquiv : (p : Fin numParts) → (hp : isAtom p = true) →
    { x : Fin D.N // partOf x = p } ≃ Fin (atom p hp).graph.n
  /-- Every state keeps its own physical image. -/
  atom_proj_eq : ∀ (p : Fin numParts) (hp : isAtom p = true) (x : { x : Fin D.N // partOf x = p }),
    D.proj x.1 = (atom p hp).proj (atomEquiv p hp x)
  /-- Every internal arc of `D` inside atom `p` has length `≥` internal distance in `(atom p hp).graph`. -/
  atom_internal_arc_ge : ∀ (p : Fin numParts) (hp : isAtom p = true) (e : Fin D.M)
      (hs : partOf (D.src e) = p) (hd : partOf (D.dst e) = p),
    (atom p hp).graph.toMultigraph.dist
      (atomEquiv p hp ⟨D.src e, hs⟩) (atomEquiv p hp ⟨D.dst e, hd⟩) ≤ (D.len e : WithTop ℝ)
  /-- Total internal edge count across disjoint atoms is at most `D.M`. -/
  atom_edges_sum_le :
    (∑ p : { p : Fin numParts // isAtom p = true }, (atom p.1 p.2).graph.m) ≤ D.M
  /-- Hierarchy forest over the `numParts` parts (Definition 4.1 on parts). -/
  K : ℕ
  parent : Fin K → Option (Fin K)
  depth : Fin K → ℕ
  depth_root : ∀ u, parent u = none → depth u = 0
  depth_child : ∀ u p, parent u = some p → depth u = depth p + 1
  partLeaf : Fin numParts → Fin K
  partLeaf_inj : Function.Injective partLeaf
  partLeaf_is_leaf : ∀ p u, parent u ≠ some (partLeaf p)
  isInternal : Fin K → Bool
  isInternal_iff : ∀ u, isInternal u = true ↔ u ∉ Set.range partLeaf
  internal_deg_ge_two : ∀ u, isInternal u = true →
    2 ≤ (Finset.univ.filter fun c : Fin K => parent c = some u).card
  height : Fin K → ℝ
  height_pos : ∀ u, isInternal u = true → 0 < height u
  height_mono : ∀ u p, isInternal u = true → parent u = some p → height u ≤ height p
  c0 : ℝ
  c0_ge_two : 2 ≤ c0
  links : List (PhysLink D)
  rootRank : Fin K → ℕ
  childRank : Fin K → Fin K → ℕ
  isAnc : Fin K → Fin K → Prop
  isAnc_refl : ∀ u, isAnc u u
  isAnc_parent : ∀ u p, parent u = some p → ∀ a, isAnc a u ↔ a = u ∨ isAnc a p
  isAnc_root : ∀ r a, parent r = none → isAnc a r → a = r
  rootOf : Fin K → Fin K
  rootOf_isRoot : ∀ u, parent (rootOf u) = none
  rootOf_anc : ∀ u, isAnc (rootOf u) u
  root_acyclic : ∀ e : Fin D.M,
    rootOf (partLeaf (partOf (D.src e))) ≠ rootOf (partLeaf (partOf (D.dst e))) →
    rootRank (rootOf (partLeaf (partOf (D.src e)))) < rootRank (rootOf (partLeaf (partOf (D.dst e))))
  light_acyclic : ∀ (C c1 c2 : Fin K) (e : Fin D.M),
    isInternal C = true →
    parent c1 = some C → parent c2 = some C → c1 ≠ c2 →
    isAnc c1 (partLeaf (partOf (D.src e))) → isAnc c2 (partLeaf (partOf (D.dst e))) →
    D.len e < height C →
    childRank C c1 < childRank C c2
  children_connected : ∀ (C : Fin K), isInternal C = true →
    ∀ (c1 c2 : Fin K), parent c1 = some C → parent c2 = some C →
      Relation.ReflTransGen
        (fun a b : Fin K =>
          parent a = some C ∧ parent b = some C ∧
          ∃ lk ∈ links, lk.weight ≤ c0 * height C ∧
            ((isAnc a (partLeaf (partOf lk.x)) ∧ isAnc b (partLeaf (partOf lk.y))) ∨
             (isAnc b (partLeaf (partOf lk.x)) ∧ isAnc a (partLeaf (partOf lk.y)))))
        c1 c2
  /-- Every replaceable atom with a parent has cutoff `≤` its parent's height. -/
  atom_cutoff_le_parent : ∀ (p : Fin numParts) (hp : isAtom p = true) (par : Fin K),
    parent (partLeaf p) = some par → atomCutoff p hp ≤ height par

/-- A partition hierarchy has at most twice as many nodes as parts. -/
theorem PartitionHierarchy.K_le_two_mul_numParts {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) : PH.K ≤ 2 * PH.numParts := by
  classical
  let internals := Finset.univ.filter (fun u : Fin PH.K => PH.isInternal u = true)
  let leaves := Finset.univ.filter (fun u : Fin PH.K => PH.isInternal u = false)
  have hleaves_card : leaves.card = PH.numParts := by
    have heq : leaves = Finset.univ.image PH.partLeaf := by
      ext u
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        have hnot : ¬ (PH.isInternal u = true) := by simp [hf]
        rw [PH.isInternal_iff] at hnot
        push Not at hnot
        obtain ⟨x, rfl⟩ := hnot
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        cases h : PH.isInternal (PH.partLeaf x)
        · rfl
        · exact absurd ⟨x, rfl⟩ ((PH.isInternal_iff _).mp h)
    rw [heq, Finset.card_image_of_injective _ PH.partLeaf_inj, Finset.card_univ, Fintype.card_fin]
  have hsplit : internals.card + leaves.card = PH.K := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : internals ∪ leaves = Finset.univ := by
        ext u
        simp only [internals, leaves, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        cases PH.isInternal u <;> simp
      rw [hu, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [internals, leaves, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
  have hpair : Set.PairwiseDisjoint (internals : Set (Fin PH.K))
      (fun u => Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u) := by
    intro u1 _ u2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter] at hc1 hc2
    rw [hc1.2] at hc2
    exact hne (Option.some.inj hc2.2)
  have hdeg : 2 * internals.card ≤
      ∑ u ∈ internals, (Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u).card := by
    calc 2 * internals.card = ∑ _u ∈ internals, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun u hu => PH.internal_deg_ge_two u (Finset.mem_filter.mp hu).2
  have hbi : (internals.biUnion fun u => Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u).card
      ≤ PH.K := by
    simpa using Finset.card_le_univ
      (internals.biUnion fun u => Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u)
  rw [Finset.card_biUnion hpair] at hbi
  omega

/-! ## Section 4: Lemmas 5.14 (`lem:splice`) & 5.15 (`lem:substitution`) -/

section Substitution

/-- Output of Lemma 5.15 (`lem:substitution`): the substituted state graph `D'` and ordered
hierarchy `H'`, together with `oldState`, `nativeCopy`, size bounds, and Lemma 5.14 (`lem:splice`)
tight-witness preservation (with any number of visits) and no underestimates. -/
structure SubstitutedHierarchy {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) where
  D' : StateGraph phys
  N_le : D'.N ≤ 4 * D.N
  M_le : D'.M ≤ 12 * D.M + 2 * D.N
  H' : OrderedHierarchy D'
  c0_eq : H'.c0 = PH.c0
  isAnc_root : ∀ r a : Fin H'.K, H'.parent r = none → H'.isAnc a r → a = r
  oldState : Fin D'.N → Fin D.N
  proj_eq : ∀ x' : Fin D'.N, D'.proj x' = D.proj (oldState x')
  nativeCopy : Fin D.N → Fin D'.N
  oldState_nativeCopy : ∀ x : Fin D.N, oldState (nativeCopy x) = x
  /-- **Lemma 5.14 (`lem:splice`)**: Any tight walk in `D` (passing through any number of atoms
  any number of times) lifts from `nativeCopy x0` to some copy `y'` of `y` with exact length! -/
  splice_tight_walk : ∀ (sources : List (Fin phys.n × ℝ)) {x0 y : Fin D.N} {d0 : ℝ}
      (w : D.Walk x0 y),
    (d0 : WithTop ℝ) = targetDist phys sources (D.proj x0) →
    ((d0 + w.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) →
    ∃ y' : Fin D'.N, oldState y' = y ∧ ∃ w' : D'.Walk (nativeCopy x0) y', w'.len = w.len
  /-- No underestimates: every walk in `D'` respects physical distance. -/
  no_underestimates : ∀ {x' y' : Fin D'.N} (q' : D'.Walk x' y'),
    phys.dist (D'.proj x') (D'.proj y') ≤ (q'.len : WithTop ℝ)

/-- Redirect initial offers of a seeded problem on `D` to `nativeCopy` in `sub.D'`,
yielding a `SeededOrderedHierarchy sub.D'` in which every protected state of `D` retains
a protected copy! -/
def SubstitutedHierarchy.toSeeded {phys : Multigraph} {D : StateGraph phys}
    {PH : PartitionHierarchy D} (sub : SubstitutedHierarchy PH)
    (sources : List (Fin phys.n × ℝ))
    (initOffer : Fin D.N → WithTop ℝ)
    (hfeas : ∀ x : Fin D.N, targetDist phys sources (D.proj x) ≤ initOffer x) :
    SeededOrderedHierarchy sub.D' where
  toOrderedHierarchy := sub.H'
  sources := sources
  initOffer := fun x' =>
    if x' = sub.nativeCopy (sub.oldState x') then initOffer (sub.oldState x') else ⊤
  init_feasible := fun x' => by
    split_ifs
    · rw [sub.proj_eq x']; exact hfeas (sub.oldState x')
    · exact le_top

/-- **Corollary of Lemma 5.14 (`lem:splice`)**: If state `y` of `D` has a tight witness under
`(sources, initOffer)`, then there is a copy `y'` of `y` (`sub.oldState y' = y`) that is
`Protected` in `sub.toSeeded sources initOffer hfeas`! -/
theorem SubstitutedHierarchy.protected_preserved {phys : Multigraph} {D : StateGraph phys}
    {PH : PartitionHierarchy D} (sub : SubstitutedHierarchy PH)
    (sources : List (Fin phys.n × ℝ))
    (initOffer : Fin D.N → WithTop ℝ)
    (hfeas : ∀ x : Fin D.N, targetDist phys sources (D.proj x) ≤ initOffer x)
    {x0 y : Fin D.N} {d0 : ℝ} (hinit : initOffer x0 = (d0 : WithTop ℝ))
    (w : D.Walk x0 y)
    (htight : ((d0 + w.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y)) :
    ∃ y' : Fin sub.D'.N, sub.oldState y' = y ∧
      (sub.toSeeded sources initOffer hfeas).Protected y' := by
  have hd0_eq : (d0 : WithTop ℝ) = targetDist phys sources (D.proj x0) := by
    apply le_antisymm
    · have htri := targetDist_le_add_dist phys sources (D.proj x0) (D.proj y)
      have hle := htri.trans (add_le_add_right w.phys_dist_le _)
      rw [← htight] at hle
      cases hdx : targetDist phys sources (D.proj x0) with
      | top => exact le_top
      | coe dx =>
        rw [hdx, ← WithTop.coe_add] at hle
        exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hle])
    · rw [← hinit]; exact hfeas x0
  obtain ⟨y', hy', w', hw'⟩ := sub.splice_tight_walk sources w hd0_eq htight
  refine ⟨y', hy', ⟨{
    start := sub.nativeCopy x0
    walk := w'
    startVal := d0
    init_eq := by
      classical
      change (if sub.nativeCopy x0 = sub.nativeCopy (sub.oldState (sub.nativeCopy x0))
        then initOffer (sub.oldState (sub.nativeCopy x0)) else ⊤) = (d0 : WithTop ℝ)
      rw [sub.oldState_nativeCopy x0, if_pos rfl, hinit]
    tight := by rw [hw', sub.proj_eq y', hy']; exact htight }⟩⟩

/-- Helper: split a walk starting in part `p` into its maximal prefix staying inside part `p`
and the remaining suffix (either empty or starting with an arc exiting part `p`). -/
theorem splitWalkInPart {phys : Multigraph} {D : StateGraph phys}
    {numParts : ℕ} (partOf : Fin D.N → Fin numParts) (p : Fin numParts) :
    ∀ {a b : Fin D.N} (w : D.Walk a b), partOf a = p →
      ∃ (u : Fin D.N) (w_in : D.Walk a u) (w_out : D.Walk u b),
        partOf u = p ∧
        w.len = w_in.len + w_out.len ∧
        w.edges = w_in.edges + w_out.edges ∧
        StateWalkAllArcs (fun e => partOf (D.src e) = p ∧ partOf (D.dst e) = p) w_in ∧
        (w_out.edges = 0 ∧ u = b ∨
          ∃ (v : Fin D.N) (e_ex : Fin D.M) (hs : D.src e_ex = u) (hd : D.dst e_ex = v)
            (rest : D.Walk v b),
            partOf v ≠ p ∧ w_out.len = D.len e_ex + rest.len ∧ rest.edges + 1 = w_out.edges)
  | a, _, .nil _, ha =>
    ⟨a, .nil a, .nil a, ha, by simp [StateGraph.Walk.len], rfl, trivial, Or.inl ⟨rfl, rfl⟩⟩
  | a, b, @StateGraph.Walk.cons _ _ _ c _ e hs hd rest, ha => by
    by_cases hc : partOf c = p
    · obtain ⟨u, w_in, w_out, hu, hlen, hed, hall, htail⟩ := splitWalkInPart partOf p rest hc
      refine ⟨u, .cons e hs hd w_in, w_out, hu, ?_, ?_, ?_, htail⟩
      · simp only [StateGraph.Walk.len, hlen, add_assoc]
      · simp only [StateGraph.Walk.edges, hed]; omega
      · exact ⟨⟨hs ▸ ha, hd ▸ hc⟩, hall⟩
    · refine ⟨a, .nil a, .cons e hs hd rest, ha, by simp [StateGraph.Walk.len],
        by simp [StateGraph.Walk.edges], trivial, Or.inr ⟨c, e, hs, hd, rest, hc, rfl, rfl⟩⟩

/-- Prefix tightness for a walk decomposition `w.len = w1.len + w2.len`. -/
theorem prefix_tight_of_split {phys : Multigraph} {D : StateGraph phys}
    (sources : List (Fin phys.n × ℝ)) {x y z : Fin D.N} {d0 : ℝ}
    (w1 : D.Walk x y) (w2 : D.Walk y z)
    (hx : (d0 : WithTop ℝ) = targetDist phys sources (D.proj x))
    (hz : ((d0 + (w1.len + w2.len) : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj z)) :
    ((d0 + w1.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) := by
  apply le_antisymm
  · have htri := targetDist_le_add_dist phys sources (D.proj y) (D.proj z)
    have hle := htri.trans (add_le_add_right w2.phys_dist_le _)
    rw [← hz] at hle
    cases hdy : targetDist phys sources (D.proj y) with
    | top => exact le_top
    | coe dy =>
      rw [hdy, ← WithTop.coe_add] at hle
      exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hle])
  · have htri := targetDist_le_add_dist phys sources (D.proj x) (D.proj y)
    calc targetDist phys sources (D.proj y)
        ≤ targetDist phys sources (D.proj x) + phys.dist (D.proj x) (D.proj y) := htri
      _ ≤ (d0 : WithTop ℝ) + (w1.len : WithTop ℝ) := add_le_add (le_of_eq hx.symm) w1.phys_dist_le
      _ = ((d0 + w1.len : ℝ) : WithTop ℝ) := (WithTop.coe_add _ _).symm

end Substitution

end SSSP.Local
