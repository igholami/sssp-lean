import SSSP.Outer.OuterAtoms

/-!
# Generic Laminar Partition Hierarchy Builder (Section 8.2)

A laminar family of part unions (`PartitionLaminarSpec`) directly induces a
`PartitionHierarchy` with `c0 = 2` (`buildLaminarPartitionHierarchy`).
-/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 4b: Generic Laminar `PartitionHierarchy` Builder -/

section PartitionLaminar

/-- Specification of a laminar family of part-unions over a partition of `Fin D.N`,
directly inducing a `PartitionHierarchy D` with `c0 = 2`. -/
structure PartitionLaminarSpec {phys : Multigraph} (D : StateGraph phys) where
  numParts : ℕ
  partOf : Fin D.N → Fin numParts
  partOf_surj : Function.Surjective partOf
  isAtom : Fin numParts → Bool
  singleton_unique : ∀ p, isAtom p = false → ∀ x y, partOf x = p → partOf y = p → x = y
  atomCutoff : (p : Fin numParts) → isAtom p = true → ℝ
  atom : (p : Fin numParts) → (hp : isAtom p = true) → ReplaceableAtom phys (atomCutoff p hp)
  atomEquiv : (p : Fin numParts) → (hp : isAtom p = true) →
    { x : Fin D.N // partOf x = p } ≃ Fin (atom p hp).graph.n
  atom_proj_eq : ∀ p hp x, D.proj x.1 = (atom p hp).proj (atomEquiv p hp x)
  atom_internal_arc_ge : ∀ p hp e hs hd,
    (atom p hp).graph.toMultigraph.dist
      (atomEquiv p hp ⟨D.src e, hs⟩) (atomEquiv p hp ⟨D.dst e, hd⟩) ≤ (D.len e : WithTop ℝ)
  atom_edges_sum_le :
    (∑ p : { p : Fin numParts // isAtom p = true }, (atom p.1 p.2).graph.m) ≤ D.M
  /-- Laminar family of clusters (each a nonempty union of parts). -/
  clusters : Finset (Finset (Fin D.N))
  nonempty_mem : ∀ C ∈ clusters, C.Nonempty
  partSet_mem : ∀ p : Fin numParts, (Finset.univ.filter fun x => partOf x = p) ∈ clusters
  cluster_is_partUnion : ∀ C ∈ clusters, ∀ x ∈ C, ∀ y : Fin D.N, partOf y = partOf x → y ∈ C
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A
  height : Finset (Fin D.N) → ℝ
  height_pos : ∀ C ∈ clusters, (∃ x ∈ C, ∃ y ∈ C, partOf x ≠ partOf y) → 0 < height C
  height_mono : ∀ A ∈ clusters, ∀ B ∈ clusters,
    (∃ x ∈ A, ∃ y ∈ A, partOf x ≠ partOf y) → A ⊂ B → height A ≤ height B
  atom_cutoff_le : ∀ (p : Fin numParts) (hp : isAtom p = true) (C : Finset (Fin D.N)),
    C ∈ clusters → (Finset.univ.filter fun x => partOf x = p) ⊂ C → atomCutoff p hp ≤ height C
  subclusters_lt_scc : ∀ C ∈ clusters, (∃ x ∈ C, ∃ y ∈ C, partOf x ≠ partOf y) →
    ∀ x ∈ C, ∀ y ∈ C,
      (∃ M ∈ clusters, M ⊂ C ∧ x ∈ M ∧ y ∈ M) ↔
        StateDirSCC D (fun e => D.len e < height C) x y
  cluster_conn_scc : ∀ C ∈ clusters, (∃ x ∈ C, ∃ y ∈ C, partOf x ≠ partOf y) →
    ∃ P : Fin D.M → Prop,
      (∀ e, P e → D.len e ≤ 2 * height C) ∧
      (∀ x ∈ C, ∀ y : Fin D.N, y ∈ C ↔ StateDirSCC D P x y)
  roots_global_scc : ∀ x y : Fin D.N,
    (∃ R ∈ clusters, x ∈ R ∧ y ∈ R) ↔ StateDirSCC D (fun _ => True) x y

/-- Construct a full `PartitionHierarchy D` (with `c0 = 2`) from any `PartitionLaminarSpec D`. -/
noncomputable def buildLaminarPartitionHierarchy {phys : Multigraph} {D : StateGraph phys}
    (L : PartitionLaminarSpec D) : PartitionHierarchy D := by
  classical
  let partSet : Fin L.numParts → Finset (Fin D.N) :=
    fun p => Finset.univ.filter fun x => L.partOf x = p
  have partSet_ne : ∀ p, (partSet p).Nonempty := fun p => by
    obtain ⟨x, hx⟩ := L.partOf_surj p; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have partSet_inj : Function.Injective partSet := fun p1 p2 h => by
    obtain ⟨x, hx⟩ := partSet_ne p1
    have hx2 : x ∈ partSet p2 := h ▸ hx
    exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx2).2
  let K : ℕ := L.clusters.card
  let eqv : { C : Finset (Fin D.N) // C ∈ L.clusters } ≃ Fin K := Fintype.equivFinOfCardEq (by simp [K])
  let cl : Fin K → Finset (Fin D.N) := fun u => (eqv.symm u).1
  have cl_mem : ∀ u : Fin K, cl u ∈ L.clusters := fun u => (eqv.symm u).2
  have cl_inj : Function.Injective cl := fun u v huv => eqv.symm.injective (Subtype.ext huv)
  let supers : Fin K → Finset (Fin K) := fun u => Finset.univ.filter fun b => cl u ⊂ cl b
  have supers_total : ∀ u a b : Fin K, a ∈ supers u → b ∈ supers u → cl a ⊆ cl b ∨ cl b ⊆ cl a := by
    intro u a b ha hb
    have hua : cl u ⊂ cl a := (Finset.mem_filter.mp ha).2
    have hub : cl u ⊂ cl b := (Finset.mem_filter.mp hb).2
    obtain ⟨x, hx⟩ := L.nonempty_mem (cl u) (cl_mem u)
    rcases L.laminar (cl a) (cl_mem a) (cl b) (cl_mem b) with hdisj | hsub | hsub
    · exfalso; exact Finset.disjoint_left.mp hdisj (hua.1 hx) (hub.1 hx)
    · exact Or.inl hsub
    · exact Or.inr hsub
  let parentFn : Fin K → Option (Fin K) := fun u =>
    if h : (supers u).Nonempty then
      some ((supers u).exists_min_image (fun b => (cl b).card) h).choose
    else none
  have parent_some_iff : ∀ u p : Fin K,
      parentFn u = some p ↔ cl u ⊂ cl p ∧ ∀ b : Fin K, cl u ⊂ cl b → cl p ⊆ cl b := by
    intro u p
    constructor
    · intro hp
      dsimp only [parentFn] at hp
      split_ifs at hp with hne
      · have hpeq : p = ((supers u).exists_min_image (fun b => (cl b).card) hne).choose :=
          (Option.some.inj hp).symm
        subst hpeq
        have hspec := ((supers u).exists_min_image (fun b => (cl b).card) hne).choose_spec
        have hup : cl u ⊂ cl _ := (Finset.mem_filter.mp hspec.1).2
        refine ⟨hup, fun b hub => ?_⟩
        have hb_mem : b ∈ supers u := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hub⟩
        have hcard := hspec.2 b hb_mem
        rcases supers_total u _ b hspec.1 hb_mem with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 hcard).symm.subset
    · rintro ⟨hup, hmin⟩
      have hne : (supers u).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hup⟩⟩
      dsimp only [parentFn]; rw [dif_pos hne]; congr 1
      have hspec := ((supers u).exists_min_image (fun b => (cl b).card) hne).choose_spec
      set q := ((supers u).exists_min_image (fun b => (cl b).card) hne).choose
      have huq : cl u ⊂ cl q := (Finset.mem_filter.mp hspec.1).2
      have hpq : cl p ⊆ cl q := hmin q huq
      have hcard : (cl q).card ≤ (cl p).card := hspec.2 p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hup⟩)
      exact cl_inj (Finset.eq_of_subset_of_card_le hpq hcard).symm
  have parent_none_iff : ∀ u : Fin K, parentFn u = none ↔ ∀ b : Fin K, ¬ (cl u ⊂ cl b) := by
    intro u
    dsimp only [parentFn]
    split_ifs with hne
    · simp only [reduceCtorEq, false_iff, not_forall, not_not]
      obtain ⟨b, hb⟩ := hne; exact ⟨b, (Finset.mem_filter.mp hb).2⟩
    · simp only [true_iff]; intro b hb; exact hne ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let depthFn : Fin K → ℕ := fun u => (supers u).card
  have hdepth_root : ∀ u, parentFn u = none → depthFn u = 0 := by
    intro u hu; rw [parent_none_iff] at hu; dsimp only [depthFn, supers]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro b _; exact hu b
  have hdepth_child : ∀ u p, parentFn u = some p → depthFn u = depthFn p + 1 := by
    intro u p hp
    obtain ⟨hup, hmin⟩ := (parent_some_iff u p).mp hp
    have heq : supers u = insert p (supers p) := by
      ext b; simp only [supers, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hub
        have hpb := hmin b hub
        by_cases hbp : b = p
        · exact Or.inl hbp
        · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hpb, fun he => hbp (cl_inj he.symm)⟩)
      · rintro (rfl | hpb); exact hup; exact lt_trans hup hpb
    have hp_not : p ∉ supers p := by simp [supers]
    dsimp only [depthFn]; rw [heq, Finset.card_insert_of_notMem hp_not]
  let partLeafFn : Fin L.numParts → Fin K := fun p => eqv ⟨partSet p, L.partSet_mem p⟩
  have cl_partLeaf : ∀ p : Fin L.numParts, cl (partLeafFn p) = partSet p := fun p => by
    dsimp only [cl, partLeafFn]; rw [Equiv.symm_apply_apply]
  have hpartLeaf_inj : Function.Injective partLeafFn := fun p1 p2 h => by
    have hcl := congrArg cl h; rw [cl_partLeaf, cl_partLeaf] at hcl; exact partSet_inj hcl
  have hpartLeaf_is_leaf : ∀ p u, parentFn u ≠ some (partLeafFn p) := by
    intro p u hp
    obtain ⟨hup, _⟩ := (parent_some_iff u (partLeafFn p)).mp hp
    rw [cl_partLeaf] at hup
    obtain ⟨x, hx⟩ := L.nonempty_mem (cl u) (cl_mem u)
    have hxp : L.partOf x = p := (Finset.mem_filter.mp (hup.1 hx)).2
    have hsub : partSet p ⊆ cl u := fun y hy =>
      L.cluster_is_partUnion (cl u) (cl_mem u) x hx y ((Finset.mem_filter.mp hy).2.trans hxp.symm)
    exact (Finset.ssubset_iff_subset_ne.mp hup).2 (Finset.Subset.antisymm hup.1 hsub)
  have hmulti_iff : ∀ u : Fin K,
      (∃ x ∈ cl u, ∃ y ∈ cl u, L.partOf x ≠ L.partOf y) ↔ u ∉ Set.range partLeafFn := by
    intro u
    constructor
    · rintro ⟨x, hx, y, hy, hne⟩ ⟨p, rfl⟩
      rw [cl_partLeaf] at hx hy
      exact hne ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · intro hnot
      by_contra hall
      push Not at hall
      obtain ⟨x, hx⟩ := L.nonempty_mem (cl u) (cl_mem u)
      have heq : cl u = partSet (L.partOf x) := by
        ext y
        simp only [partSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hy => (hall x hx y hy).symm, fun hy => L.cluster_is_partUnion (cl u) (cl_mem u) x hx y hy⟩
      exact hnot ⟨L.partOf x, cl_inj (by rw [cl_partLeaf, heq])⟩
  let isIntFn : Fin K → Bool := fun u => decide (∃ x ∈ cl u, ∃ y ∈ cl u, L.partOf x ≠ L.partOf y)
  have hisInt_iff : ∀ u, isIntFn u = true ↔ u ∉ Set.range partLeafFn := by
    intro u; simp only [isIntFn, decide_eq_true_eq]; exact hmulti_iff u
  let isAncFn : Fin K → Fin K → Prop := fun a u => cl u ⊆ cl a
  have hisAnc_refl : ∀ u, isAncFn u u := fun _ => Finset.Subset.refl _
  have hisAnc_parent : ∀ u p, parentFn u = some p → ∀ a, isAncFn a u ↔ a = u ∨ isAncFn a p := by
    intro u p hp a
    obtain ⟨hup, hmin⟩ := (parent_some_iff u p).mp hp
    dsimp only [isAncFn]
    constructor
    · intro hua
      by_cases hau : a = u
      · exact Or.inl hau
      · exact Or.inr (hmin a (Finset.ssubset_iff_subset_ne.mpr ⟨hua, fun he => hau (cl_inj he.symm)⟩))
    · rintro (rfl | hpa); exact Finset.Subset.refl _; exact Finset.Subset.trans hup.1 hpa
  have hisAnc_root : ∀ r a, parentFn r = none → isAncFn a r → a = r := by
    intro r a hr har
    by_contra hne
    exact (parent_none_iff r).mp hr a (Finset.ssubset_iff_subset_ne.mpr ⟨har, fun he => hne (cl_inj he.symm)⟩)
  have exists_child_of_ssubset : ∀ u C : Fin K, cl u ⊂ cl C →
      ∃ c : Fin K, parentFn c = some C ∧ cl u ⊆ cl c := by
    intro u C huC
    have hgen : ∀ d (a : Fin K), cl a ⊂ cl C → depthFn a - depthFn C = d →
        ∃ c : Fin K, parentFn c = some C ∧ cl a ⊆ cl c := by
      intro d
      induction d with
      | zero =>
        intro a haC hd0
        cases hp : parentFn a with
        | none => exact absurd haC ((parent_none_iff a).mp hp C)
        | some p =>
          have hdp := hdepth_child a p hp
          obtain ⟨_, hmin⟩ := (parent_some_iff a p).mp hp
          have hpC : cl p ⊆ cl C := hmin C haC
          have hsub_sup : supers C ⊆ supers p := fun b hb =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, Finset.ssubset_of_subset_of_ssubset hpC (Finset.mem_filter.mp hb).2⟩
          have hdC_le : depthFn C ≤ depthFn p := Finset.card_le_card hsub_sup
          omega
      | succ d ih =>
        intro a haC hd
        cases hp : parentFn a with
        | none => exact absurd haC ((parent_none_iff a).mp hp C)
        | some p =>
          by_cases hpC_eq : p = C
          · subst hpC_eq; exact ⟨a, hp, Finset.Subset.refl _⟩
          · obtain ⟨hap, hmin⟩ := (parent_some_iff a p).mp hp
            have hpC : cl p ⊂ cl C := Finset.ssubset_iff_subset_ne.mpr ⟨hmin C haC, fun he => hpC_eq (cl_inj he)⟩
            have hdp := hdepth_child a p hp
            have hsub_sup : supers C ⊆ supers p := fun b hb =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, lt_trans hpC (Finset.mem_filter.mp hb).2⟩
            have hdC_le : depthFn C ≤ depthFn p := Finset.card_le_card hsub_sup
            obtain ⟨c, hcC, hpc⟩ := ih p hpC (by omega)
            exact ⟨c, hcC, Finset.Subset.trans hap.1 hpc⟩
    exact hgen _ u huC rfl
  have children_disjoint : ∀ C c1 c2 : Fin K,
      parentFn c1 = some C → parentFn c2 = some C → c1 ≠ c2 → Disjoint (cl c1) (cl c2) := by
    intro C c1 c2 h1 h2 hne
    obtain ⟨hc1C, hmin1⟩ := (parent_some_iff c1 C).mp h1
    obtain ⟨hc2C, hmin2⟩ := (parent_some_iff c2 C).mp h2
    rcases L.laminar (cl c1) (cl_mem c1) (cl c2) (cl_mem c2) with hdisj | hsub | hsub
    · exact hdisj
    · exfalso
      have hss : cl c1 ⊂ cl c2 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hne (cl_inj he)⟩
      exact (Finset.ssubset_iff_subset_ne.mp hc2C).2 (Finset.Subset.antisymm hc2C.1 (hmin1 c2 hss))
    · exfalso
      have hss : cl c2 ⊂ cl c1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hne (cl_inj he.symm)⟩
      exact (Finset.ssubset_iff_subset_ne.mp hc1C).2 (Finset.Subset.antisymm hc1C.1 (hmin2 c1 hss))
  have hdeg2 : ∀ u, isIntFn u = true →
      2 ≤ (Finset.univ.filter fun c : Fin K => parentFn c = some u).card := by
    intro u hu
    obtain ⟨x, hx, _, _, hne_p⟩ := (by simpa [isIntFn] using hu : ∃ x ∈ cl u, ∃ y ∈ cl u, L.partOf x ≠ L.partOf y)
    have hx_sub : partSet (L.partOf x) ⊆ cl u := fun w hw =>
      L.cluster_is_partUnion (cl u) (cl_mem u) x hx w (Finset.mem_filter.mp hw).2
    have hx_ss : cl (partLeafFn (L.partOf x)) ⊂ cl u := by
      rw [cl_partLeaf]
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hx_sub, fun he => (hisInt_iff u).mp hu ⟨L.partOf x, cl_inj (by rw [cl_partLeaf, he])⟩⟩
    obtain ⟨c1, hc1u, _⟩ := exists_child_of_ssubset (partLeafFn (L.partOf x)) u hx_ss
    have hc1_ss : cl c1 ⊂ cl u := ((parent_some_iff c1 u).mp hc1u).1
    obtain ⟨z, hzu, hzc1⟩ := Finset.exists_of_ssubset hc1_ss
    have hz_sub : partSet (L.partOf z) ⊆ cl u := fun w hw =>
      L.cluster_is_partUnion (cl u) (cl_mem u) z hzu w (Finset.mem_filter.mp hw).2
    have hz_ss : cl (partLeafFn (L.partOf z)) ⊂ cl u := by
      rw [cl_partLeaf]
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hz_sub, fun he => (hisInt_iff u).mp hu ⟨L.partOf z, cl_inj (by rw [cl_partLeaf, he])⟩⟩
    obtain ⟨c2, hc2u, hzc2⟩ := exists_child_of_ssubset (partLeafFn (L.partOf z)) u hz_ss
    have hne : c1 ≠ c2 := fun he => by
      subst he; rw [cl_partLeaf] at hzc2
      exact hzc1 (hzc2 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩))
    have hsub : ({c1, c2} : Finset (Fin K)) ⊆ Finset.univ.filter fun c : Fin K => parentFn c = some u := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [hc1u, hc2u]
    calc 2 = ({c1, c2} : Finset (Fin K)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  let allSupers : Fin K → Finset (Fin K) := fun u => Finset.univ.filter fun b => cl u ⊆ cl b
  have allSupers_ne : ∀ u, (allSupers u).Nonempty := fun u =>
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.Subset.refl _⟩⟩
  let rootFn : Fin K → Fin K := fun u =>
    ((allSupers u).exists_max_image (fun b => (cl b).card) (allSupers_ne u)).choose
  have hroot_anc : ∀ u, isAncFn (rootFn u) u := fun u =>
    (Finset.mem_filter.mp ((allSupers u).exists_max_image (fun b => (cl b).card) (allSupers_ne u)).choose_spec.1).2
  have hroot_isRoot : ∀ u, parentFn (rootFn u) = none := by
    intro u; rw [parent_none_iff]; intro b hb
    have hspec := ((allSupers u).exists_max_image (fun b => (cl b).card) (allSupers_ne u)).choose_spec
    have hub : b ∈ allSupers u := Finset.mem_filter.mpr ⟨Finset.mem_univ b, Finset.Subset.trans (hroot_anc u) hb.1⟩
    have hle : (cl b).card ≤ (cl (rootFn u)).card := hspec.2 b hub
    have hlt : (cl (rootFn u)).card < (cl b).card := Finset.card_lt_card hb
    omega
  have roots_disjoint : ∀ r1 r2 : Fin K,
      parentFn r1 = none → parentFn r2 = none → r1 ≠ r2 → Disjoint (cl r1) (cl r2) := by
    intro r1 r2 h1 h2 hne
    rcases L.laminar (cl r1) (cl_mem r1) (cl r2) (cl_mem r2) with hdisj | hsub | hsub
    · exact hdisj
    · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hne (cl_inj he)⟩) ((parent_none_iff r1).mp h1 r2)
    · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hne (cl_inj he.symm)⟩) ((parent_none_iff r2).mp h2 r1)
  -- Acyclicity of interroot arcs:
  let rootRel : Fin K → Fin K → Prop := fun r1 r2 =>
    parentFn r1 = none ∧ parentFn r2 = none ∧ r1 ≠ r2 ∧
    ∃ e : Fin D.M, D.src e ∈ cl r1 ∧ D.dst e ∈ cl r2
  have hrootRel_reach : ∀ r1 r2 : Fin K, Relation.TransGen rootRel r1 r2 →
      ∃ x ∈ cl r1, ∃ y ∈ cl r2, StateDirReach D (fun _ => True) x y := by
    intro r1 r2 h
    induction h with
    | single hr =>
      obtain ⟨_, _, _, e, hx, hy⟩ := hr
      exact ⟨D.src e, hx, D.dst e, hy, ⟨.cons e rfl rfl (.nil _), trivial, trivial⟩⟩
    | @tail b c _ hbc ih =>
      obtain ⟨x, hx, y, hy, hxy⟩ := ih
      obtain ⟨_, _, _, e, hsrc, hdst⟩ := hbc
      have hy_src : StateDirSCC D (fun _ => True) y (D.src e) :=
        (L.roots_global_scc y (D.src e)).mp ⟨cl b, cl_mem b, hy, hsrc⟩
      exact ⟨x, hx, D.dst e, hdst,
        stateDirReach_trans (stateDirReach_trans hxy hy_src.1)
          ⟨.cons e rfl rfl (.nil _), trivial, trivial⟩⟩
  have hrootRel_acyc : ∀ r : Fin K, ¬ Relation.TransGen rootRel r r := by
    intro r hr
    cases hr with
    | single h1 => exact h1.2.2.1 rfl
    | tail hrb hbr =>
      rename_i b
      obtain ⟨x, hx, y, hy, hxy⟩ := hrootRel_reach r b hrb
      obtain ⟨hb_root, hr_root, hbr_ne, e, hsrc, hdst⟩ := hbr
      have h1 := ((L.roots_global_scc y (D.src e)).mp ⟨cl b, cl_mem b, hy, hsrc⟩).1
      have h2 : StateDirReach D (fun _ => True) (D.src e) (D.dst e) :=
        ⟨.cons e rfl rfl (.nil _), trivial, trivial⟩
      have h3 := ((L.roots_global_scc (D.dst e) x).mp ⟨cl r, cl_mem r, hdst, hx⟩).1
      have hscc : StateDirSCC D (fun _ => True) x y :=
        ⟨hxy, stateDirReach_trans h1 (stateDirReach_trans h2 h3)⟩
      obtain ⟨R, hRmem, hxR, hyR⟩ := (L.roots_global_scc x y).mpr hscc
      let uR : Fin K := eqv ⟨R, hRmem⟩
      have huR_cl : cl uR = R := by dsimp only [cl, uR]; rw [Equiv.symm_apply_apply]
      have hRr : R ⊆ cl r := by
        rcases L.laminar R hRmem (cl r) (cl_mem r) with hd | hsub | hsub
        · exact absurd hxR (Finset.disjoint_right.mp hd hx)
        · exact hsub
        · by_cases heq : R = cl r
          · exact heq.subset
          · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq h.symm⟩)
              (fun h => (parent_none_iff r).mp hr_root uR (by rwa [huR_cl]))
      have hRb : R ⊆ cl b := by
        rcases L.laminar R hRmem (cl b) (cl_mem b) with hd | hsub | hsub
        · exact absurd hyR (Finset.disjoint_right.mp hd hy)
        · exact hsub
        · by_cases heq : R = cl b
          · exact heq.subset
          · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq h.symm⟩)
              (fun h => (parent_none_iff b).mp hb_root uR (by rwa [huR_cl]))
      exact Finset.disjoint_left.mp (roots_disjoint b r hb_root hr_root hbr_ne) (hRb hxR) (hRr hxR)
  let childRel : Fin K → Fin K → Fin K → Prop := fun C c1 c2 =>
    isIntFn C = true ∧ parentFn c1 = some C ∧ parentFn c2 = some C ∧ c1 ≠ c2 ∧
    ∃ e : Fin D.M, D.len e < L.height (cl C) ∧ D.src e ∈ cl c1 ∧ D.dst e ∈ cl c2
  have hchildRel_reach : ∀ C c1 c2 : Fin K, Relation.TransGen (childRel C) c1 c2 →
      ∃ x ∈ cl c1, ∃ y ∈ cl c2, StateDirReach D (fun e => D.len e < L.height (cl C)) x y := by
    intro C c1 c2 h
    induction h with
    | single hc =>
      obtain ⟨_, _, _, _, e, hlt, hx, hy⟩ := hc
      exact ⟨D.src e, hx, D.dst e, hy, ⟨.cons e rfl rfl (.nil _), hlt, trivial⟩⟩
    | @tail b c _ hbc ih =>
      obtain ⟨x, hx, y, hy, hxy⟩ := ih
      obtain ⟨hInt, hpb, _, _, e, hlt, hsrc, hdst⟩ := hbc
      have h2C : ∃ x ∈ cl C, ∃ y ∈ cl C, L.partOf x ≠ L.partOf y := by simpa [isIntFn] using hInt
      have hbC : cl b ⊂ cl C := ((parent_some_iff b C).mp hpb).1
      have hy_src : StateDirSCC D (fun e => D.len e < L.height (cl C)) y (D.src e) :=
        (L.subclusters_lt_scc (cl C) (cl_mem C) h2C y (hbC.1 hy) (D.src e) (hbC.1 hsrc)).mp
          ⟨cl b, cl_mem b, hbC, hy, hsrc⟩
      exact ⟨x, hx, D.dst e, hdst,
        stateDirReach_trans (stateDirReach_trans hxy hy_src.1)
          ⟨.cons e rfl rfl (.nil _), hlt, trivial⟩⟩
  have hchildRel_acyc : ∀ C c : Fin K, ¬ Relation.TransGen (childRel C) c c := by
    intro C c hc
    cases hc with
    | single h1 => exact h1.2.2.2.1 rfl
    | tail hcb hbc =>
      rename_i b
      obtain ⟨x, hx, y, hy, hxy⟩ := hchildRel_reach C c b hcb
      obtain ⟨hInt, hpb, hpc, hbc_ne, e, hlt, hsrc, hdst⟩ := hbc
      have h2C : ∃ x ∈ cl C, ∃ y ∈ cl C, L.partOf x ≠ L.partOf y := by simpa [isIntFn] using hInt
      have hbC : cl b ⊂ cl C := ((parent_some_iff b C).mp hpb).1
      have hcC : cl c ⊂ cl C := ((parent_some_iff c C).mp hpc).1
      have h1 := ((L.subclusters_lt_scc (cl C) (cl_mem C) h2C y (hbC.1 hy) (D.src e) (hbC.1 hsrc)).mp
        ⟨cl b, cl_mem b, hbC, hy, hsrc⟩).1
      have h2 : StateDirReach D (fun e => D.len e < L.height (cl C)) (D.src e) (D.dst e) :=
        ⟨.cons e rfl rfl (.nil _), hlt, trivial⟩
      have h3 := ((L.subclusters_lt_scc (cl C) (cl_mem C) h2C (D.dst e) (hcC.1 hdst) x (hcC.1 hx)).mp
        ⟨cl c, cl_mem c, hcC, hdst, hx⟩).1
      have hscc : StateDirSCC D (fun e => D.len e < L.height (cl C)) x y :=
        ⟨hxy, stateDirReach_trans h1 (stateDirReach_trans h2 h3)⟩
      obtain ⟨M, hMmem, hMC, hxM, hyM⟩ :=
        (L.subclusters_lt_scc (cl C) (cl_mem C) h2C x (hcC.1 hx) y (hbC.1 hy)).mpr hscc
      let uM : Fin K := eqv ⟨M, hMmem⟩
      have huM_cl : cl uM = M := by dsimp only [cl, uM]; rw [Equiv.symm_apply_apply]
      obtain ⟨d, hdC, hMd⟩ := exists_child_of_ssubset uM C (huM_cl.symm ▸ hMC)
      rw [huM_cl] at hMd
      have hdc : d = c := by
        by_contra hne
        exact Finset.disjoint_left.mp (children_disjoint C d c hdC hpc hne) (hMd hxM) hx
      have hdb : d = b := by
        by_contra hne
        exact Finset.disjoint_left.mp (children_disjoint C d b hdC hpb hne) (hMd hyM) hy
      exact hbc_ne (hdb.symm.trans hdc)
  exact
    { numParts := L.numParts
      partOf := L.partOf
      partOf_surj := L.partOf_surj
      isAtom := L.isAtom
      singleton_unique := L.singleton_unique
      atomCutoff := L.atomCutoff
      atom := L.atom
      atomEquiv := L.atomEquiv
      atom_proj_eq := L.atom_proj_eq
      atom_internal_arc_ge := L.atom_internal_arc_ge
      atom_edges_sum_le := L.atom_edges_sum_le
      K := K
      parent := parentFn
      depth := depthFn
      depth_root := hdepth_root
      depth_child := hdepth_child
      partLeaf := partLeafFn
      partLeaf_inj := hpartLeaf_inj
      partLeaf_is_leaf := hpartLeaf_is_leaf
      isInternal := isIntFn
      isInternal_iff := hisInt_iff
      internal_deg_ge_two := hdeg2
      height := fun u => L.height (cl u)
      height_pos := fun u hu => L.height_pos (cl u) (cl_mem u) (by simpa [isIntFn] using hu)
      height_mono := fun u p hu hp =>
        L.height_mono (cl u) (cl_mem u) (cl p) (cl_mem p) (by simpa [isIntFn] using hu)
          ((parent_some_iff u p).mp hp).1
      c0 := 2
      c0_ge_two := le_refl 2
      links := allArcLinks D
      rootRank := dagRank rootRel
      childRank := fun C => dagRank (childRel C)
      isAnc := isAncFn
      isAnc_refl := hisAnc_refl
      isAnc_parent := hisAnc_parent
      isAnc_root := hisAnc_root
      rootOf := rootFn
      rootOf_isRoot := hroot_isRoot
      rootOf_anc := hroot_anc
      root_acyclic := fun e hne => by
        apply dagRank_lt_of_rel hrootRel_acyc
        refine ⟨hroot_isRoot _, hroot_isRoot _, hne, e, ?_, ?_⟩
        · have := hroot_anc (partLeafFn (L.partOf (D.src e)))
          dsimp only [isAncFn] at this; rw [cl_partLeaf] at this
          exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        · have := hroot_anc (partLeafFn (L.partOf (D.dst e)))
          dsimp only [isAncFn] at this; rw [cl_partLeaf] at this
          exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      light_acyclic := fun C c1 c2 e hInt hp1 hp2 hne ha1 ha2 hlt => by
        apply dagRank_lt_of_rel (hchildRel_acyc C)
        refine ⟨hInt, hp1, hp2, hne, e, hlt, ?_, ?_⟩
        · dsimp only [isAncFn] at ha1; rw [cl_partLeaf] at ha1
          exact ha1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        · dsimp only [isAncFn] at ha2; rw [cl_partLeaf] at ha2
          exact ha2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      children_connected := fun C hInt c1 c2 hp1 hp2 => by
        have h2C : ∃ x ∈ cl C, ∃ y ∈ cl C, L.partOf x ≠ L.partOf y := by simpa [isIntFn] using hInt
        obtain ⟨P, hPle, hPscc⟩ := L.cluster_conn_scc (cl C) (cl_mem C) h2C
        obtain ⟨x, hx⟩ := L.nonempty_mem (cl c1) (cl_mem c1)
        obtain ⟨y, hy⟩ := L.nonempty_mem (cl c2) (cl_mem c2)
        have hc1C : cl c1 ⊂ cl C := ((parent_some_iff c1 C).mp hp1).1
        have hc2C : cl c2 ⊂ cl C := ((parent_some_iff c2 C).mp hp2).1
        obtain ⟨⟨w, hw⟩, hret⟩ := (hPscc x (hc1C.1 hx) y).mp (hc2C.1 hy)
        have hwalk_conn : ∀ {a b : Fin D.N} (q : D.Walk a b),
            StateWalkAllArcs P q → StateDirReach D P b x →
            ∀ (ca cb : Fin K), parentFn ca = some C → parentFn cb = some C →
              a ∈ cl ca → b ∈ cl cb →
              Relation.ReflTransGen
                (fun u v : Fin K =>
                  parentFn u = some C ∧ parentFn v = some C ∧
                  ∃ lk ∈ allArcLinks D, lk.weight ≤ 2 * L.height (cl C) ∧
                    ((isAncFn u (partLeafFn (L.partOf lk.x)) ∧ isAncFn v (partLeafFn (L.partOf lk.y))) ∨
                     (isAncFn v (partLeafFn (L.partOf lk.x)) ∧ isAncFn u (partLeafFn (L.partOf lk.y)))))
                ca cb := by
          intro a b q
          induction q with
          | nil a =>
            intro _ _ ca cb hpa hpb ha hb
            have heq : ca = cb := by
              by_contra hne
              exact Finset.disjoint_left.mp (children_disjoint C ca cb hpa hpb hne) ha hb
            subst heq; exact Relation.ReflTransGen.refl
          | cons e hsrc hdst rest ih =>
            rename_i a₀ b₀ c₀
            intro ⟨hPe, hrest⟩ hbx ca cb hpa hpb ha0 hcb
            have ha0C : a₀ ∈ cl C := (((parent_some_iff ca C).mp hpa).1).1 ha0
            have hxa0 : StateDirSCC D P x a₀ := (hPscc x (hc1C.1 hx) a₀).mp ha0C
            have hxb0 : StateDirSCC D P x b₀ :=
              ⟨stateDirReach_trans hxa0.1 ⟨.cons e hsrc hdst (.nil b₀), hPe, trivial⟩,
               stateDirReach_trans ⟨rest, hrest⟩ hbx⟩
            have hb0C : b₀ ∈ cl C := (hPscc x (hc1C.1 hx) b₀).mpr hxb0
            have hb0_sub : partSet (L.partOf b₀) ⊆ cl C := fun w hw =>
              L.cluster_is_partUnion (cl C) (cl_mem C) b₀ hb0C w (Finset.mem_filter.mp hw).2
            have hb0_ss : cl (partLeafFn (L.partOf b₀)) ⊂ cl C := by
              rw [cl_partLeaf]
              exact Finset.ssubset_iff_subset_ne.mpr ⟨hb0_sub, fun he =>
                (hisInt_iff C).mp hInt ⟨L.partOf b₀, cl_inj (by rw [cl_partLeaf, he])⟩⟩
            obtain ⟨cm, hpm, hbm⟩ := exists_child_of_ssubset (partLeafFn (L.partOf b₀)) C hb0_ss
            rw [cl_partLeaf] at hbm
            have hb0m : b₀ ∈ cl cm := hbm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            have htail := ih hrest hbx cm cb hpm hpb hb0m hcb
            refine Relation.ReflTransGen.head ?_ htail
            refine ⟨hpa, hpm,
              { x := D.src e, y := D.dst e, weight := D.len e,
                weight_nonneg := D.len_nonneg e, certified := D.arc_feasible e },
              mem_allArcLinks D e, hPle e hPe, Or.inl ⟨?_, ?_⟩⟩
            · dsimp only [isAncFn]; rw [cl_partLeaf, hsrc]
              exact fun w hw => L.cluster_is_partUnion (cl ca) (cl_mem ca) a₀ ha0 w (Finset.mem_filter.mp hw).2
            · dsimp only [isAncFn]; rw [cl_partLeaf, hdst]
              exact fun w hw => L.cluster_is_partUnion (cl cm) (cl_mem cm) b₀ hb0m w (Finset.mem_filter.mp hw).2
        exact hwalk_conn w hw hret c1 c2 hp1 hp2 hx hy
      atom_cutoff_le_parent := fun p hp par hpar => by
        have hss : cl (partLeafFn p) ⊂ cl par := ((parent_some_iff (partLeafFn p) par).mp hpar).1
        rw [cl_partLeaf] at hss
        exact L.atom_cutoff_le p hp (cl par) (cl_mem par) hss }

end PartitionLaminar

end SSSP.Outer
