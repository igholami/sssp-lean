import SSSP.Outer.OuterAtoms

/-!
# Outer Laminar Partition Hierarchy (Section 8.2 / Lemma 8.4)

Formalizes:
1. Generic laminar `PartitionHierarchy` builder (`PartitionLaminarSpec`,
   `buildLaminarPartitionHierarchy`).
2. Certified `outerPartitionHierarchy` on `outerStateGraph` with `c0 = 2`
   (`outerPartitionHierarchy_c0`) and all atoms of size `< b`.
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


/-! ## Section 2: Outer Laminar Partition Hierarchy (`outerPartitionHierarchy`) -/

section OuterPartitionHierarchy

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
  (ctx : OuterGridCtx D cert hmst)

set_option maxHeartbeats 3200000 in
/-- **Outer `PartitionHierarchy` (Section 8.2 / Lemma 8.4)**:
Builds a certified `PartitionHierarchy (outerStateGraph D cert hmst)` with `c0 = 2` whose parts are
singletons and subthreshold `< ctx.blkCutoff B` atoms (each of size `< b`). -/
noncomputable def outerPartitionHierarchy :
    PartitionHierarchy (outerStateGraph D cert hmst) := by
  classical
  let P := outerRadialParams D cert hmst
  let DS := outerStateGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  let sccLtZ : ℝ → Fin DS.N → Finset (Fin DS.N) := fun W u =>
    Finset.univ.filter fun v => StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < W) u v
  let sccAll : Fin DS.N → Finset (Fin DS.N) := fun u =>
    Finset.univ.filter fun v => StateDirSCC DS (fun _ => True) u v
  let isSepBlk : Fin P.numBlocks → Prop := fun B => 2 ≤ blockSize P B ∧ ¬ ctx.blkAligned B
  let leafPartCl : Finset (Finset (Fin DS.N)) :=
    Finset.univ.image fun p : Fin (outerNumParts D cert hmst ctx) => outerPartStates D cert hmst ctx p
  let type2Cl : Finset (Finset (Fin DS.N)) :=
    (Finset.univ : Finset (Fin P.numBlocks)).biUnion fun B =>
      if isSepBlk B then
        (Finset.range ctx.localSteps).biUnion fun r =>
          let h0 := (2 : ℝ) ^ r * ctx.blkCutoff B
          let u0 := ctx.sepUpper B r
          if h0 < u0 then
            ((blockStates P B).image fun z => sccLtZ u0 (eqv (.ord z))).filter fun C =>
              ∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < h0) u v
          else ∅
      else ∅
  let type3Cl : Finset (Finset (Fin DS.N)) :=
    (Finset.univ : Finset (Fin ctx.globGrid.len)).biUnion fun k =>
      let h0 := ctx.globGrid.base k
      let u0 := 2 * h0
      ((Finset.univ : Finset (Fin DS.N)).image fun u => sccLtZ u0 u).filter fun C =>
        (∃ u ∈ C, IsOuterGlobActive D cert hmst ctx u0 (eqv.symm u)) ∧
        (∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < h0) u v)
  let nonLeafCl : Finset (Finset (Fin DS.N)) := type2Cl ∪ type3Cl
  let allClusters : Finset (Finset (Fin DS.N)) := leafPartCl ∪ nonLeafCl
  let IsPartLevelCluster : Finset (Fin DS.N) → ℝ → ℝ → Prop := fun C h u0 =>
    0 < h ∧ h < u0 ∧ u0 ≤ 2 * h ∧
    (∀ u ∈ C, ∀ v : Fin DS.N, v ∈ C ↔ StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < u0) u v) ∧
    (∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < h) u v)
  -- Helper: any `IsPartLevelCluster` has at least two distinct parts!
  have hplc_multi : ∀ C h u0, IsPartLevelCluster C h u0 →
      ∃ u ∈ C, ∃ v ∈ C, outerPartOf D cert hmst ctx u ≠ outerPartOf D cert hmst ctx v := by
    intro C h u0 ⟨hh_pos, _, _, _, u, hu, v, hv, hnscc⟩
    refine ⟨u, hu, v, hv, fun heq => hnscc ?_⟩
    exact sameOuterPart_implies_zeroed_scc D cert hmst ctx hh_pos
      ((outerPartOf_eq_iff D cert hmst ctx u v).mp heq)
  -- Specs of Type 2 and Type 3 clusters:
  have htype2_spec : ∀ C ∈ type2Cl,
      ∃ (B : Fin P.numBlocks) (r : ℕ),
        isSepBlk B ∧ r < ctx.localSteps ∧
        (2 : ℝ) ^ r * ctx.blkCutoff B < ctx.sepUpper B r ∧
        ctx.sepUpper B r ≤ 2 * ((2 : ℝ) ^ r * ctx.blkCutoff B) ∧
        (∀ u ∈ C, ∃ ou : StateVertex P, eqv.symm u = .ord ou ∧ P.blockOf ou = B) ∧
        IsPartLevelCluster C ((2 : ℝ) ^ r * ctx.blkCutoff B) (ctx.sepUpper B r) := by
    intro C hC
    simp only [type2Cl, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
    obtain ⟨B, hC⟩ := hC; split_ifs at hC with hSep
    · simp only [Finset.mem_biUnion, Finset.mem_range] at hC
      obtain ⟨r, hr, hC⟩ := hC; split_ifs at hC with hlt
      · simp only [Finset.mem_filter, Finset.mem_image] at hC
        obtain ⟨⟨z0, hz0, rfl⟩, hsplit⟩ := hC
        have hz0B : P.blockOf z0 = B := (Finset.mem_filter.mp hz0).2
        have ht_pos : 0 < ctx.blkCutoff B := ctx.blkCutoff_pos B hSep.1
        have hh0_pos : 0 < (2 : ℝ) ^ r * ctx.blkCutoff B := mul_pos (pow_pos (by norm_num) r) ht_pos
        have hu0_pos : 0 < ctx.sepUpper B r := lt_trans hh0_pos hlt
        have hu0_le : ctx.sepUpper B r ≤ 2 * ((2 : ℝ) ^ r * ctx.blkCutoff B) := by
          have := ctx.sepUpper_le_double B r; rw [pow_succ] at this; linarith
        refine ⟨B, r, hSep, hr, hlt, hu0_le, fun u hu => ?_, hh0_pos, hlt, hu0_le, fun u hu v => ?_, hsplit⟩
        · have hscc := (Finset.mem_filter.mp hu).2
          rcases (zeroed_scc_iff_part_or_join D cert hmst ctx hu0_pos _ u).mp hscc with hsp | hjoin
          · rcases hsp with heq | ⟨B', ox', oy', _, h1, h2, h1B, h2B, _⟩
            · exact ⟨z0, by rw [← heq, Equiv.symm_apply_apply], hz0B⟩
            · rw [Equiv.symm_apply_apply] at h1
              have hox : ox' = z0 := AugState.ord.inj h1.symm; subst hox
              have hBeq : B' = B := h1B.symm.trans hz0B; subst hBeq
              exact ⟨oy', h2, h2B⟩
          · rw [Equiv.symm_apply_apply] at hjoin
            apply outerJoinConnected_block_isol D cert hmst _ hz0B hjoin
            intro w hwB th hth hlt_th
            have hAtt : ctx.blkHasAtt B := (ctx.blkHasAtt_iff B).mpr ⟨w, hwB, by rw [hth]; exact WithTop.coe_lt_top _⟩
            obtain ⟨thU, aU, _, _, ha_le, _, hth_const, _, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B hSep.1 hSep.2 hAtt
            have := WithTop.coe_injective (hth.symm.trans (hth_const w hwB))
            rw [hsep_eq r] at hlt_th; have := lt_of_lt_of_le hlt_th (min_le_right _ _); linarith
        · have hscc0 := (Finset.mem_filter.mp hu).2
          simp only [sccLtZ, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hv => stateDirSCC_trans (stateDirSCC_symm hscc0) hv, fun huv => stateDirSCC_trans hscc0 huv⟩
      · exact absurd hC (Finset.notMem_empty _)
    · exact absurd hC (Finset.notMem_empty _)
  have htype3_spec : ∀ C ∈ type3Cl,
      ∃ k : Fin ctx.globGrid.len,
        (∃ u ∈ C, IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k) (eqv.symm u)) ∧
        IsPartLevelCluster C (ctx.globGrid.base k) (2 * ctx.globGrid.base k) := by
    intro C hC
    simp only [type3Cl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image] at hC
    obtain ⟨k, ⟨u0, rfl⟩, hact, hsplit⟩ := hC
    have hk_pos := ctx.globGrid.base_pos k
    refine ⟨k, hact, hk_pos, by linarith, le_refl _, fun u hu v => ?_, hsplit⟩
    have hscc0 := (Finset.mem_filter.mp hu).2
    simp only [sccLtZ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => stateDirSCC_trans (stateDirSCC_symm hscc0) hv, fun huv => stateDirSCC_trans hscc0 huv⟩
  -- Key Lemma: if `u ∈ C` (`C ∈ type3Cl` at `k`) has `eqv.symm u = .ord ou` in nonsingleton `B`,
  -- then `ctx.blkCutoff B ≤ base k` and if `¬ blkAligned B` then `blkHasAtt B ∧ ∀ r, sepUpper B r < base k`!
  have htype3_block_bound : ∀ {C : Finset (Fin DS.N)} {k : Fin ctx.globGrid.len}
      (hact : ∃ u ∈ C, IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k) (eqv.symm u))
      (hlc : IsPartLevelCluster C (ctx.globGrid.base k) (2 * ctx.globGrid.base k))
      {B : Fin P.numBlocks} (hns : 2 ≤ blockSize P B)
      {u : Fin DS.N} (huC : u ∈ C) {ou : StateVertex P} (hou : eqv.symm u = .ord ou) (houB : P.blockOf ou = B),
      ctx.blkCutoff B ≤ ctx.globGrid.base k ∧
      (¬ ctx.blkAligned B → ctx.blkHasAtt B ∧ ∀ r, ctx.sepUpper B r < ctx.globGrid.base k) := by
    intro C k ⟨uact, huactC, hact_u⟩ hlc B hns u huC ou hou houB
    have hscc := (hlc.2.2.2.1 u huC uact).mp huactC
    have h2k_pos : 0 < 2 * ctx.globGrid.base k := by linarith [ctx.globGrid.base_pos k]
    rcases (zeroed_scc_iff_part_or_join D cert hmst ctx h2k_pos u uact).mp hscc with hsp | hjoin
    · -- `u` and `uact` are in the SAME part! Since `u` is in `B`, `uact` is also in `B`, and `hact_u` holds at `uact`!
      have hact_same : ∃ oz : StateVertex P, eqv.symm uact = .ord oz ∧ P.blockOf oz = B := by
        rcases hsp with rfl | ⟨B', ox', oy', _, h1, h2, h1B, h2B, _⟩
        · exact ⟨ou, hou, houB⟩
        · have heq := AugState.ord.inj (hou.symm.trans h1); subst heq
          have hBeq := houB.symm.trans h1B; subst hBeq
          exact ⟨oy', h2, h2B⟩
      obtain ⟨oz, hoz, hozB⟩ := hact_same
      rw [hoz] at hact_u
      exact outer_active_overlap_block_bound D cert hmst ctx hns hozB Relation.ReflTransGen.refl hact_u
    · rw [hou] at hjoin
      exact outer_active_overlap_block_bound D cert hmst ctx hns houB hjoin hact_u
  -- Pairwise ordering between Type 2 and Type 3:
  have h23_order : ∀ {A C : Finset (Fin DS.N)}, ¬ Disjoint A C →
      ∀ (B : Fin P.numBlocks) (r : ℕ), isSepBlk B →
        (∀ u ∈ A, ∃ ou : StateVertex P, eqv.symm u = .ord ou ∧ P.blockOf ou = B) →
        IsPartLevelCluster A ((2 : ℝ) ^ r * ctx.blkCutoff B) (ctx.sepUpper B r) →
      ∀ (k : Fin ctx.globGrid.len),
        (∃ u ∈ C, IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k) (eqv.symm u)) →
        IsPartLevelCluster C (ctx.globGrid.base k) (2 * ctx.globGrid.base k) →
        ctx.sepUpper B r < ctx.globGrid.base k ∧ A ⊂ C := by
    intro A C hnd B r hSep hAblk hlcA k hactC hlcC
    obtain ⟨u0, hu0A, hu0C⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨ou0, hou0, hou0B⟩ := hAblk u0 hu0A
    have ⟨_, hna⟩ := htype3_block_bound hactC hlcC hSep.1 hu0C hou0 hou0B
    have hsep_lt : ctx.sepUpper B r < ctx.globGrid.base k := (hna hSep.2).2 r
    have hsub : A ⊆ C := fun v hv =>
      (hlcC.2.2.2.1 u0 hu0C v).mpr
        (stateDirSCC_mono (fun i hi => lt_trans hi (lt_trans hsep_lt (by linarith [ctx.globGrid.base_pos k])))
          ((hlcA.2.2.2.1 u0 hu0A v).mp hv))
    have hne : A ≠ C := by
      rintro rfl
      obtain ⟨u, hu, v, hv, hnscc⟩ := hlcC.2.2.2.2
      exact hnscc (stateDirSCC_mono (fun i hi => lt_trans hi hsep_lt) ((hlcA.2.2.2.1 u hu v).mp hv))
    exact ⟨hsep_lt, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩
  have htype_disj_23 : ∀ C, C ∈ type2Cl → C ∈ type3Cl → False := by
    intro C h2 h3
    obtain ⟨B, r, hSep, _, _, _, hCblk, hlc2⟩ := htype2_spec C h2
    obtain ⟨k, hact, hlc3⟩ := htype3_spec C h3
    obtain ⟨u0, hu0, _, _, _⟩ := hplc_multi C _ _ hlc2
    have hss := (h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0, hu0⟩) B r hSep hCblk hlc2 k hact hlc3).2
    exact (Finset.ssubset_iff_subset_ne.mp hss).2 rfl
  -- Canonical height and upper bound on `nonLeafCl`:
  let heightFn : Finset (Fin DS.N) → ℝ := fun C =>
    if h2 : C ∈ type2Cl then (2 : ℝ) ^ (htype2_spec C h2).choose_spec.choose * ctx.blkCutoff (htype2_spec C h2).choose
    else if h3 : C ∈ type3Cl then ctx.globGrid.base (htype3_spec C h3).choose
    else 0
  let upperFn : Finset (Fin DS.N) → ℝ := fun C =>
    if h2 : C ∈ type2Cl then ctx.sepUpper (htype2_spec C h2).choose (htype2_spec C h2).choose_spec.choose
    else if h3 : C ∈ type3Cl then 2 * ctx.globGrid.base (htype3_spec C h3).choose
    else 0
  have hcanon_lc : ∀ C ∈ nonLeafCl, IsPartLevelCluster C (heightFn C) (upperFn C) := by
    intro C hC
    simp only [nonLeafCl, Finset.mem_union] at hC
    rcases hC with h2 | h3
    · simp only [heightFn, upperFn, dif_pos h2]; exact (htype2_spec C h2).choose_spec.choose_spec.2.2.2.2.2
    · have hn2 : C ∉ type2Cl := fun h2 => htype_disj_23 C h2 h3
      simp only [heightFn, upperFn, dif_neg hn2, dif_pos h3]; exact (htype3_spec C h3).choose_spec.2
  -- Every cluster in `allClusters` is a nonempty union of parts!
  have hall_nonempty : ∀ C ∈ allClusters, C.Nonempty := by
    intro C hC
    simp only [allClusters, Finset.mem_union] at hC
    rcases hC with hleaf | hnl
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hleaf
      exact outerPartStates_nonempty D cert hmst ctx p
    · obtain ⟨u, hu, _, _, _⟩ := hplc_multi C _ _ (hcanon_lc C hnl)
      exact ⟨u, hu⟩
  have hall_partUnion : ∀ C ∈ allClusters, ∀ x ∈ C, ∀ y : Fin DS.N,
      outerPartOf D cert hmst ctx y = outerPartOf D cert hmst ctx x → y ∈ C := by
    intro C hC x hx y hyx
    simp only [allClusters, Finset.mem_union] at hC
    rcases hC with hleaf | hnl
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hleaf
      have hxp : outerPartOf D cert hmst ctx x = p := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx.trans hxp⟩
    · have hlc := hcanon_lc C hnl
      have hu_pos : 0 < upperFn C := lt_trans hlc.1 hlc.2.1
      have hsp : SameOuterPart D cert hmst ctx x y := (outerPartOf_eq_iff D cert hmst ctx x y).mp hyx.symm
      exact (hlc.2.2.2.1 x hx y).mpr (sameOuterPart_implies_zeroed_scc D cert hmst ctx hu_pos hsp)
  have hmem_nonLeaf_of_multi : ∀ C ∈ allClusters,
      (∃ x ∈ C, ∃ y ∈ C, outerPartOf D cert hmst ctx x ≠ outerPartOf D cert hmst ctx y) →
      C ∈ nonLeafCl := by
    intro C hC ⟨x, hx, y, hy, hne⟩
    simp only [allClusters, Finset.mem_union] at hC
    rcases hC with hleaf | hnl
    · exfalso
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hleaf
      exact hne ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · exact hnl
  -- Pairwise comparison for `nonLeafCl`:
  have hpair_compare : ∀ {A B : Finset (Fin DS.N)}, A ∈ nonLeafCl → B ∈ nonLeafCl → ¬ Disjoint A B →
      A ⊆ B ∨ B ⊆ A := by
    intro A B hA hB hnd
    obtain ⟨u0, hu0A, hu0B⟩ := Finset.not_disjoint_iff.mp hnd
    simp only [nonLeafCl, Finset.mem_union] at hA hB
    rcases hA with hA2 | hA3 <;> rcases hB with hB2 | hB3
    · obtain ⟨BA, rA, _, _, _, _, hAblk, hlcA⟩ := htype2_spec A hA2
      obtain ⟨BB, rB, _, _, _, _, hBblk, hlcB⟩ := htype2_spec B hB2
      obtain ⟨oA, hoA, hoAB⟩ := hAblk u0 hu0A
      obtain ⟨oB, hoB, hoBB⟩ := hBblk u0 hu0B
      have heq_o : oA = oB := AugState.ord.inj (hoA.symm.trans hoB); subst heq_o
      have hBeq : BA = BB := hoAB.symm.trans hoBB; subst hBeq
      rcases le_total rA rB with hle | hle
      · left; intro v hv
        exact (hlcB.2.2.2.1 u0 hu0B v).mpr (stateDirSCC_mono (fun i hi => lt_of_lt_of_le hi (ctx.sepUpper_mono BA hle)) ((hlcA.2.2.2.1 u0 hu0A v).mp hv))
      · right; intro v hv
        exact (hlcA.2.2.2.1 u0 hu0A v).mpr (stateDirSCC_mono (fun i hi => lt_of_lt_of_le hi (ctx.sepUpper_mono BA hle)) ((hlcB.2.2.2.1 u0 hu0B v).mp hv))
    · obtain ⟨BA, rA, hSepA, _, _, _, hAblk, hlcA⟩ := htype2_spec A hA2
      obtain ⟨kB, hactB, hlcB⟩ := htype3_spec B hB3
      exact Or.inl (h23_order hnd BA rA hSepA hAblk hlcA kB hactB hlcB).2.1
    · obtain ⟨kA, hactA, hlcA⟩ := htype3_spec A hA3
      obtain ⟨BB, rB, hSepB, _, _, _, hBblk, hlcB⟩ := htype2_spec B hB2
      exact Or.inr (h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩) BB rB hSepB hBblk hlcB kA hactA hlcA).2.1
    · obtain ⟨kA, _, hlcA⟩ := htype3_spec A hA3
      obtain ⟨kB, _, hlcB⟩ := htype3_spec B hB3
      rcases le_total (ctx.globGrid.base kA) (ctx.globGrid.base kB) with hle | hle
      · left; intro v hv
        exact (hlcB.2.2.2.1 u0 hu0B v).mpr (stateDirSCC_mono (fun i hi => lt_of_lt_of_le hi (by linarith)) ((hlcA.2.2.2.1 u0 hu0A v).mp hv))
      · right; intro v hv
        exact (hlcA.2.2.2.1 u0 hu0A v).mpr (stateDirSCC_mono (fun i hi => lt_of_lt_of_le hi (by linarith)) ((hlcB.2.2.2.1 u0 hu0B v).mp hv))
  -- Laminarity of `allClusters`:
  have hlaminar : ∀ A ∈ allClusters, ∀ B ∈ allClusters, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
    intro A hA B hB
    by_cases hdisj : Disjoint A B
    · exact Or.inl hdisj
    · right
      obtain ⟨u0, hu0A, hu0B⟩ := Finset.not_disjoint_iff.mp hdisj
      simp only [allClusters, Finset.mem_union] at hA hB
      rcases hA with hAl | hAnl <;> rcases hB with hBl | hBnl
      · obtain ⟨pA, _, rfl⟩ := Finset.mem_image.mp hAl
        obtain ⟨pB, _, rfl⟩ := Finset.mem_image.mp hBl
        have hp : pA = pB := (Finset.mem_filter.mp hu0A).2.symm.trans (Finset.mem_filter.mp hu0B).2
        subst hp; exact Or.inl (Finset.Subset.refl _)
      · obtain ⟨pA, _, rfl⟩ := Finset.mem_image.mp hAl
        have hpA : outerPartOf D cert hmst ctx u0 = pA := (Finset.mem_filter.mp hu0A).2
        exact Or.inl fun v hv => hall_partUnion B (Finset.mem_union_right _ hBnl) u0 hu0B v
          ((Finset.mem_filter.mp hv).2.trans hpA.symm)
      · obtain ⟨pB, _, rfl⟩ := Finset.mem_image.mp hBl
        have hpB : outerPartOf D cert hmst ctx u0 = pB := (Finset.mem_filter.mp hu0B).2
        exact Or.inr fun v hv => hall_partUnion A (Finset.mem_union_right _ hAnl) u0 hu0A v
          ((Finset.mem_filter.mp hv).2.trans hpB.symm)
      · exact hpair_compare hAnl hBnl hdisj
  -- Strict nesting implies strict height ordering (`heightFn A < heightFn B ∧ upperFn A ≤ heightFn B`):
  have hnest_order : ∀ {A B : Finset (Fin DS.N)}, A ∈ nonLeafCl → B ∈ nonLeafCl → A ⊂ B →
      heightFn A < heightFn B ∧ upperFn A ≤ heightFn B := by
    intro A B hA hB hAB
    obtain ⟨u0, hu0A, _, _, _⟩ := hplc_multi A _ _ (hcanon_lc A hA)
    have hu0B : u0 ∈ B := hAB.1 hu0A
    have hnd : ¬ Disjoint A B := Finset.not_disjoint_iff.mpr ⟨u0, hu0A, hu0B⟩
    have hlcA := hcanon_lc A hA; have hlcB := hcanon_lc B hB
    simp only [nonLeafCl, Finset.mem_union] at hA hB
    rcases hA with hA2 | hA3 <;> rcases hB with hB2 | hB3
    · set BA := (htype2_spec A hA2).choose; set rA := (htype2_spec A hA2).choose_spec.choose
      set BB := (htype2_spec B hB2).choose; set rB := (htype2_spec B hB2).choose_spec.choose
      have hspA := (htype2_spec A hA2).choose_spec.choose_spec
      have hspB := (htype2_spec B hB2).choose_spec.choose_spec
      obtain ⟨oA, hoA, hoAB⟩ := hspA.2.2.2.2.1 u0 hu0A
      obtain ⟨oB, hoB, hoBB⟩ := hspB.2.2.2.2.1 u0 hu0B
      have heq_o : oA = oB := AugState.ord.inj (hoA.symm.trans hoB); subst heq_o
      have hBeq : BA = BB := hoAB.symm.trans hoBB
      have hrA_lt_rB : rA < rB := by
        by_contra hge; push Not at hge
        have hsep_le : ctx.sepUpper BB rB ≤ ctx.sepUpper BA rA := by rw [← hBeq]; exact ctx.sepUpper_mono BA hge
        have hBA : B ⊆ A := fun v hv => (hlcA.2.2.2.1 u0 hu0A v).mpr
          (stateDirSCC_mono (fun i hi => by
            have h1 : zeroedOuterLen D cert hmst ctx i < ctx.sepUpper BB rB := by simpa [upperFn, hB2, BB, rB] using hi
            simpa [upperFn, hA2, BA, rA] using lt_of_lt_of_le h1 hsep_le) ((hlcB.2.2.2.1 u0 hu0B v).mp hv))
        exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
      have ht_pos : 0 < ctx.blkCutoff BA := ctx.blkCutoff_pos BA hspA.1.1
      have huA_le_hB : ctx.sepUpper BA rA ≤ (2 : ℝ) ^ rB * ctx.blkCutoff BB := by
        rw [← hBeq]
        have hpow : (2 : ℝ) ^ (rA + 1) ≤ (2 : ℝ) ^ rB := pow_le_pow_right₀ (by norm_num) (by omega)
        exact (ctx.sepUpper_le_double BA rA).trans (mul_le_mul_of_nonneg_right hpow (le_of_lt ht_pos))
      have hA_eq : heightFn A = (2 : ℝ) ^ rA * ctx.blkCutoff BA := by simp [heightFn, hA2, BA, rA]
      have hB_eq : heightFn B = (2 : ℝ) ^ rB * ctx.blkCutoff BB := by simp [heightFn, hB2, BB, rB]
      have huA_eq : upperFn A = ctx.sepUpper BA rA := by simp [upperFn, hA2, BA, rA]
      exact ⟨by rw [hA_eq, hB_eq]; exact lt_of_lt_of_le hspA.2.2.1 huA_le_hB,
             by rw [huA_eq, hB_eq]; exact huA_le_hB⟩
    · have hnB2 : B ∉ type2Cl := fun h => htype_disj_23 B h hB3
      have hspA := (htype2_spec A hA2).choose_spec.choose_spec
      have hspB := (htype3_spec B hB3).choose_spec
      have ⟨hu_lt_k, _⟩ := h23_order hnd _ _ hspA.1 hspA.2.2.2.2.1 hspA.2.2.2.2.2 _ hspB.1 hspB.2
      have hA_eq : heightFn A = (2 : ℝ) ^ (htype2_spec A hA2).choose_spec.choose * ctx.blkCutoff (htype2_spec A hA2).choose := by
        simp [heightFn, hA2]
      have huA_eq : upperFn A = ctx.sepUpper (htype2_spec A hA2).choose (htype2_spec A hA2).choose_spec.choose := by
        simp [upperFn, hA2]
      have hB_eq : heightFn B = ctx.globGrid.base (htype3_spec B hB3).choose := by simp [heightFn, hnB2, hB3]
      exact ⟨by rw [hA_eq, hB_eq]; exact lt_trans hspA.2.2.1 hu_lt_k,
             by rw [huA_eq, hB_eq]; exact le_of_lt hu_lt_k⟩
    · exfalso
      have hspA := (htype3_spec A hA3).choose_spec
      have hspB := (htype2_spec B hB2).choose_spec.choose_spec
      have hBA := (h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩)
        _ _ hspB.1 hspB.2.2.2.2.1 hspB.2.2.2.2.2 _ hspA.1 hspA.2).2
      exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA.1)
    · have hnA2 : A ∉ type2Cl := fun h => htype_disj_23 A h hA3
      have hnB2 : B ∉ type2Cl := fun h => htype_disj_23 B h hB3
      set kA := (htype3_spec A hA3).choose; set kB := (htype3_spec B hB3).choose
      have hk_lt : kA.val < kB.val := by
        by_contra hge; push Not at hge
        have hbase : ctx.globGrid.base kB ≤ ctx.globGrid.base kA := by
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [show kB = kA from Fin.ext heq]
          · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos kB]
        have hBA : B ⊆ A := fun v hv => (hlcA.2.2.2.1 u0 hu0A v).mpr
          (stateDirSCC_mono (fun i hi => by
            have h1 : zeroedOuterLen D cert hmst ctx i < 2 * ctx.globGrid.base kB := by simpa [upperFn, hnB2, hB3, kB] using hi
            simpa [upperFn, hnA2, hA3, kA] using lt_of_lt_of_le h1 (by linarith)) ((hlcB.2.2.2.1 u0 hu0B v).mp hv))
        exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
      have hstep := ctx.globGrid.base_strictMono hk_lt
      have hA_eq : heightFn A = ctx.globGrid.base kA := by simp [heightFn, hnA2, hA3, kA]
      have huA_eq : upperFn A = 2 * ctx.globGrid.base kA := by simp [upperFn, hnA2, hA3, kA]
      have hB_eq : heightFn B = ctx.globGrid.base kB := by simp [heightFn, hnB2, hB3, kB]
      exact ⟨by rw [hA_eq, hB_eq]; linarith [ctx.globGrid.base_pos kA], by rw [huA_eq, hB_eq]; exact hstep⟩
  -- Atom cutoff ≤ parent height!
  have hatom_cutoff_le : ∀ (p : Fin (outerNumParts D cert hmst ctx)) (hp : outerIsAtom D cert hmst ctx p = true)
      (C : Finset (Fin DS.N)), C ∈ allClusters → outerPartStates D cert hmst ctx p ⊂ C →
      outerAtomCutoff D cert hmst ctx p hp ≤ heightFn C := by
    intro p hp C hC hss
    have hC_nl : C ∈ nonLeafCl := by
      obtain ⟨x, hx⟩ := outerPartStates_nonempty D cert hmst ctx p
      obtain ⟨y, hyC, hyp⟩ := Finset.exists_of_ssubset hss
      have hne : outerPartOf D cert hmst ctx x ≠ outerPartOf D cert hmst ctx y := fun h => by
        have hxp : outerPartOf D cert hmst ctx x = p := (Finset.mem_filter.mp hx).2
        exact hyp (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h.symm.trans hxp⟩)
      exact hmem_nonLeaf_of_multi C hC ⟨x, hss.1 hx, y, hyC, hne⟩
    obtain ⟨x, hx⟩ := outerPartStates_nonempty D cert hmst ctx p
    have hxp : outerPartOf D cert hmst ctx x = p := (Finset.mem_filter.mp hx).2
    have hBspec := outerAtomBlock_spec D cert hmst ctx p hp
    obtain ⟨ox, hox, hoxB⟩ := hBspec.2.1 x hxp
    simp only [nonLeafCl, Finset.mem_union] at hC_nl
    rcases hC_nl with hC2 | hC3
    · set BC := (htype2_spec C hC2).choose; set rC := (htype2_spec C hC2).choose_spec.choose
      have hsp := (htype2_spec C hC2).choose_spec.choose_spec
      obtain ⟨ox', hox', hox'B⟩ := hsp.2.2.2.2.1 x (hss.1 hx)
      have heq_o := AugState.ord.inj (hox.symm.trans hox'); subst heq_o
      have hBeq : outerAtomBlock D cert hmst ctx p hp = BC := hoxB.symm.trans hox'B
      have hC_eq : heightFn C = (2 : ℝ) ^ rC * ctx.blkCutoff BC := by simp [heightFn, hC2, BC, rC]
      rw [hC_eq]; unfold outerAtomCutoff; rw [hBeq]
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ rC := one_le_pow₀ (by norm_num)
      have ht_pos : 0 < ctx.blkCutoff BC := ctx.blkCutoff_pos BC hsp.1.1
      nlinarith
    · have hnC2 : C ∉ type2Cl := fun h2 => htype_disj_23 C h2 hC3
      set kC := (htype3_spec C hC3).choose; have hsp := (htype3_spec C hC3).choose_spec
      have hC_eq : heightFn C = ctx.globGrid.base kC := by simp [heightFn, hnC2, hC3, kC]
      rw [hC_eq]; unfold outerAtomCutoff
      exact (htype3_block_bound hsp.1 hsp.2 hBspec.1 (hss.1 hx) hox hoxB).1
  -- Helper: inside ANY `C ∈ nonLeafCl` (with height `h` and upper bound `u0`), for `x ∈ C` and `y : Fin DS.N`,
  -- any two vertices in the same part inside `C` are `< h`-SCC under ORIGINAL `DS.len`!
  have hpart_orig_scc_of_mem : ∀ {C : Finset (Fin DS.N)}, C ∈ nonLeafCl →
      ∀ {x y : Fin DS.N}, x ∈ C → SameOuterPart D cert hmst ctx x y →
      StateDirSCC DS (fun i => DS.len i < heightFn C) x y := by
    intro C hC x y hxC hsp
    by_cases hxy : x = y
    · subst hxy; exact stateDirSCC_refl DS _ x
    · let p := outerPartOf D cert hmst ctx x
      have hyp : outerPartOf D cert hmst ctx y = p := ((outerPartOf_eq_iff D cert hmst ctx x y).mpr hsp).symm
      have hp_atom : outerIsAtom D cert hmst ctx p = true := by
        by_contra hnot
        exact hxy (outerPart_singleton_unique D cert hmst ctx p (Bool.eq_false_iff.mpr hnot) rfl hyp)
      have hp_sub : outerPartStates D cert hmst ctx p ⊆ C := fun w hw =>
        hall_partUnion C (Finset.mem_union_right _ hC) x hxC w (Finset.mem_filter.mp hw).2
      have hp_ss : outerPartStates D cert hmst ctx p ⊂ C := by
        obtain ⟨a, haC, b, hbC, hne⟩ := hplc_multi C _ _ (hcanon_lc C hC)
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hp_sub, fun heq => ?_⟩
        rw [← heq] at haC hbC
        exact hne ((Finset.mem_filter.mp haC).2.trans (Finset.mem_filter.mp hbC).2.symm)
      have hcut_le : outerAtomCutoff D cert hmst ctx p hp_atom ≤ heightFn C :=
        hatom_cutoff_le p hp_atom C (Finset.mem_union_right _ hC) hp_ss
      rcases hsp with rfl | ⟨B, ox, oy, hns, hux, hvy, hxB, _, hconn⟩
      · exact stateDirSCC_refl DS _ x
      · obtain ⟨ox', hox', hox'B⟩ := (outerAtomBlock_spec D cert hmst ctx p hp_atom).2.1 x rfl
        have heq_o := AugState.ord.inj (hux.symm.trans hox'); subst heq_o
        have hBeq : B = outerAtomBlock D cert hmst ctx p hp_atom := hxB.symm.trans hox'B
        have hcut_le' : ctx.blkCutoff B ≤ heightFn C := by rw [hBeq]; exact hcut_le
        have hh_pos : 0 < heightFn C := (hcanon_lc C hC).1
        have hconnH : OuterJoinConnected D cert hmst (· < heightFn C) (eqv.symm x) (eqv.symm y) := by
          unfold OuterJoinConnected at hconn ⊢
          rw [hux, hvy]
          exact outerJoinConnected_mono D cert hmst (fun _ h => lt_of_lt_of_le h hcut_le') hconn
        exact (outerStateGraph_scc_iff_join D cert hmst hh_pos (fun h1 h2 => lt_of_le_of_lt h1 h2) x y).mpr hconnH
  -- Completeness: every `sccLtZ (heightFn C) u0` (`u0 ∈ C ∈ nonLeafCl`) and every `sccAll u0` is in `allClusters`!
  have hcomplete : ∀ (M : Finset (Fin DS.N)) (u0 : Fin DS.N) (hu0 : u0 ∈ M),
      ((∃ C ∈ nonLeafCl, M = sccLtZ (heightFn C) u0 ∧ u0 ∈ C) ∨ M = sccAll u0) →
      M ∈ allClusters := by
    intro M u0 hu0 hM_kind
    let p0 := outerPartOf D cert hmst ctx u0
    have hp0_sub : outerPartStates D cert hmst ctx p0 ⊆ M := by
      intro w hw
      have hsp : SameOuterPart D cert hmst ctx u0 w :=
        (outerPartOf_eq_iff D cert hmst ctx u0 w).mp ((Finset.mem_filter.mp hw).2).symm
      rcases hM_kind with ⟨C, hC_nl, rfl, _⟩ | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          sameOuterPart_implies_zeroed_scc D cert hmst ctx (hcanon_lc C hC_nl).1 hsp⟩
      · have hscc := sameOuterPart_implies_zeroed_scc D cert hmst ctx (by norm_num : (0 : ℝ) < 1) hsp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, stateDirSCC_mono (fun _ _ => trivial) hscc⟩
    let cands : Finset (Finset (Fin DS.N)) := allClusters.filter fun K => u0 ∈ K ∧ K ⊆ M
    have hcands_ne : cands.Nonempty :=
      ⟨outerPartStates D cert hmst ctx p0,
       Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p0, Finset.mem_univ p0, rfl⟩),
         Finset.mem_filter.mpr ⟨Finset.mem_univ u0, rfl⟩, hp0_sub⟩⟩
    obtain ⟨Kmax, hKmax_mem, hKmax_max⟩ := cands.exists_max_image Finset.card hcands_ne
    obtain ⟨hKmax_cl, hu0_Kmax, hKmax_sub⟩ := Finset.mem_filter.mp hKmax_mem
    by_cases heq : Kmax = M
    · exact heq ▸ hKmax_cl
    · exfalso
      have hno_bigger : ∀ K' ∈ nonLeafCl, u0 ∈ K' → K' ⊆ M → K' ⊆ Kmax := by
        intro K' hK' hu0' hK'M
        have hcard_le : K'.card ≤ Kmax.card :=
          hKmax_max K' (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hK', hu0', hK'M⟩)
        have hcomp : K' ⊆ Kmax ∨ Kmax ⊆ K' := by
          rcases hlaminar K' (Finset.mem_union_right _ hK') Kmax hKmax_cl with hdisj | h1 | h2
          · exact absurd hu0' (Finset.disjoint_left.mp hdisj |>.mt (not_not.mpr hu0_Kmax))
          · exact Or.inl h1
          · exact Or.inr h2
        rcases hcomp with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 hcard_le).symm.subset
      obtain ⟨v0, hv0M, hv0_not⟩ : ∃ v0 ∈ M, v0 ∉ Kmax := by
        by_contra hall; push Not at hall; exact heq (Finset.Subset.antisymm hKmax_sub hall)
      -- Note `¬ SameOuterPart ctx u0 v0`, because `outerPartStates p0 ⊆ Kmax`!
      have hne_sp : ¬ SameOuterPart D cert hmst ctx u0 v0 := by
        intro hsp
        exact hv0_not (hall_partUnion Kmax hKmax_cl u0 hu0_Kmax v0 ((outerPartOf_eq_iff D cert hmst ctx u0 v0).mpr hsp).symm)
      have hleM_ex : ∃ leM : ℝ → Prop, leM 0 ∧ (∀ {a c : ℝ}, a ≤ c → leM c → leM a) ∧
          (∀ v : Fin DS.N, v ∈ M ↔ (SameOuterPart D cert hmst ctx u0 v ∨
            OuterJoinConnected D cert hmst leM (eqv.symm u0) (eqv.symm v))) ∧
          (∀ (B0 : Fin P.numBlocks) (ou0 : StateVertex P) (r : ℕ),
            eqv.symm u0 = .ord ou0 → P.blockOf ou0 = B0 → isSepBlk B0 →
            leM ((2 : ℝ) ^ r * ctx.blkCutoff B0) →
            ∀ a : ℝ, a < ctx.sepUpper B0 r → leM a) ∧
          (∀ (k : Fin ctx.globGrid.len), leM (ctx.globGrid.base k) →
            (∃ u ∈ sccLtZ (2 * ctx.globGrid.base k) u0, IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k) (eqv.symm u)) →
            ∀ a : ℝ, a < 2 * ctx.globGrid.base k → leM a) := by
        rcases hM_kind with ⟨C, hC_nl, rfl, hu0C⟩ | rfl
        · have hhC_pos : 0 < heightFn C := (hcanon_lc C hC_nl).1
          refine ⟨fun a => a < heightFn C, hhC_pos, fun h1 h2 => lt_of_le_of_lt h1 h2,
            fun v => by
              simp only [sccLtZ, Finset.mem_filter, Finset.mem_univ, true_and]
              exact zeroed_scc_iff_part_or_join D cert hmst ctx hhC_pos u0 v,
            ?_, ?_⟩
          · intro B0 ou0 r hou0 hou0B hSep hlr a ha
            simp only [nonLeafCl, Finset.mem_union] at hC_nl
            rcases hC_nl with hC2 | hC3
            · set BC := (htype2_spec C hC2).choose; set rC := (htype2_spec C hC2).choose_spec.choose
              have hsp := (htype2_spec C hC2).choose_spec.choose_spec
              obtain ⟨ou', hou', hou'B⟩ := hsp.2.2.2.2.1 u0 hu0C
              have heq_o := AugState.ord.inj (hou0.symm.trans hou'); subst heq_o
              have hBeq : BC = B0 := hou'B.symm.trans hou0B
              have hC_eq : heightFn C = (2 : ℝ) ^ rC * ctx.blkCutoff BC := by simp [heightFn, hC2, BC, rC]
              rw [hC_eq, hBeq] at hlr
              have ht_pos : 0 < ctx.blkCutoff B0 := ctx.blkCutoff_pos B0 hSep.1
              have hr_lt : r < rC := by
                by_contra hge; push Not at hge
                have : (2 : ℝ) ^ rC ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hge
                nlinarith
              have hpow_le : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ rC := pow_le_pow_right₀ (by norm_num) (by omega)
              have hsep_le := (ctx.sepUpper_le_double B0 r).trans (mul_le_mul_of_nonneg_right hpow_le (le_of_lt ht_pos))
              rw [hC_eq, hBeq]; linarith
            · have hnC2 : C ∉ type2Cl := fun hc2 => htype_disj_23 C hc2 hC3
              set kC := (htype3_spec C hC3).choose; have hsp := (htype3_spec C hC3).choose_spec
              have hC_eq : heightFn C = ctx.globGrid.base kC := by simp [heightFn, hnC2, hC3, kC]
              have ⟨_, hna⟩ := htype3_block_bound hsp.1 hsp.2 hSep.1 hu0C hou0 hou0B
              rw [hC_eq]; exact lt_trans ha ((hna hSep.2).2 r)
          · intro k hlk ⟨uact, huact_in, hact⟩ a ha
            simp only [nonLeafCl, Finset.mem_union] at hC_nl
            rcases hC_nl with hC2 | hC3
            · exfalso
              set BC := (htype2_spec C hC2).choose; set rC := (htype2_spec C hC2).choose_spec.choose
              have hsp := (htype2_spec C hC2).choose_spec.choose_spec
              have hC_eq : heightFn C = (2 : ℝ) ^ rC * ctx.blkCutoff BC := by simp [heightFn, hC2, BC, rC]
              obtain ⟨ou0, hou0, hou0B⟩ := hsp.2.2.2.2.1 u0 hu0C
              have h2k_pos : 0 < 2 * ctx.globGrid.base k := by linarith [ctx.globGrid.base_pos k]
              have hlc_k : IsPartLevelCluster (sccLtZ (2 * ctx.globGrid.base k) u0) (ctx.globGrid.base k) (2 * ctx.globGrid.base k) ∨
                  ctx.blkCutoff BC ≤ ctx.globGrid.base k := by
                -- Actually we directly use `zeroed_scc_iff_part_or_join` on `huact_in`!
                right
                have hscc := (Finset.mem_filter.mp huact_in).2
                rcases (zeroed_scc_iff_part_or_join D cert hmst ctx h2k_pos u0 uact).mp hscc with hsp_ua | hjoin
                · rcases hsp_ua with rfl | ⟨B', ox', oy', _, h1, h2, h1B, h2B, _⟩
                  · rw [hou0] at hact; exact (outer_active_overlap_block_bound D cert hmst ctx hsp.1.1 hou0B Relation.ReflTransGen.refl hact).1
                  · have := AugState.ord.inj (hou0.symm.trans h1); subst this
                    have := hou0B.symm.trans h1B; subst this
                    rw [h2] at hact; exact (outer_active_overlap_block_bound D cert hmst ctx hsp.1.1 h2B Relation.ReflTransGen.refl hact).1
                · rw [hou0] at hjoin
                  exact (outer_active_overlap_block_bound D cert hmst ctx hsp.1.1 hou0B hjoin hact).1
              -- Better: get `ctx.sepUpper BC rC < ctx.globGrid.base k` directly!
              have hsep_lt : ctx.sepUpper BC rC < ctx.globGrid.base k := by
                have hscc := (Finset.mem_filter.mp huact_in).2
                rcases (zeroed_scc_iff_part_or_join D cert hmst ctx h2k_pos u0 uact).mp hscc with hsp_ua | hjoin
                · rcases hsp_ua with rfl | ⟨B', ox', oy', _, h1, h2, h1B, h2B, _⟩
                  · rw [hou0] at hact
                    exact ((outer_active_overlap_block_bound D cert hmst ctx hsp.1.1 hou0B Relation.ReflTransGen.refl hact).2 hsp.1.2).2 rC
                  · have := AugState.ord.inj (hou0.symm.trans h1); subst this
                    have := hou0B.symm.trans h1B; subst this
                    rw [h2] at hact
                    exact ((outer_active_overlap_block_bound D cert hmst ctx hsp.1.1 h2B Relation.ReflTransGen.refl hact).2 hsp.1.2).2 rC
                · rw [hou0] at hjoin
                  exact ((outer_active_overlap_block_bound D cert hmst ctx hsp.1.1 hou0B hjoin hact).2 hsp.1.2).2 rC
              rw [hC_eq] at hlk; linarith [hsp.2.2.1]
            · have hnC2 : C ∉ type2Cl := fun hc2 => htype_disj_23 C hc2 hC3
              set kC := (htype3_spec C hC3).choose
              have hC_eq : heightFn C = ctx.globGrid.base kC := by simp [heightFn, hnC2, hC3, kC]
              rw [hC_eq] at hlk ⊢
              have hk_lt : k.val < kC.val := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · rw [show k = kC from Fin.ext heq.symm] at hlk; exact lt_irrefl _ hlk
                · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos kC]
              exact lt_of_lt_of_le ha (ctx.globGrid.base_strictMono hk_lt)
        · refine ⟨fun _ => True, trivial, fun _ _ => trivial,
            fun v => by
              simp only [sccAll, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [outerStateGraph_scc_iff_join D cert hmst (leW := fun _ => True) trivial (fun _ _ => trivial)]
              constructor
              · exact Or.inr
              · rintro (hsp | hjoin)
                · have h1 := sameOuterPart_implies_zeroed_scc D cert hmst ctx (by norm_num : (0 : ℝ) < 1) hsp
                  have h2 : StateDirSCC DS (fun _ => True) u0 v := stateDirSCC_mono (fun _ _ => trivial) h1
                  exact (outerStateGraph_scc_iff_join D cert hmst (leW := fun _ => True) trivial (fun _ _ => trivial) u0 v).mp h2
                · exact hjoin,
            fun _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
      obtain ⟨leM, hleM0, hleM_down, hM_iff, hsep_leM, hglob_leM⟩ := hleM_ex
      have hjoin_v0 : OuterJoinConnected D cert hmst leM (eqv.symm u0) (eqv.symm v0) :=
        ((hM_iff v0).mp hv0M).resolve_left hne_sp
      rcases outer_join_path_classify D cert hmst ctx hleM_down (eqv.symm u0) (.inl (eqv.symm v0)) hjoin_v0 with
        heq_v0 | ⟨ox, oy, w, hox, hoy, hyB, hw_pos, hw_leM, hbm_w, hpath_w⟩ | ⟨k, hk_leM, hpath_k, zact, hzact_path, hzact_act⟩
      · exact hv0_not (by have := eqv.symm.injective (Sum.inl.inj heq_v0); rw [this]; exact hu0_Kmax)
      · -- Intra-block `blockMST` path of max weight `w`: since `¬ SameOuterPart u0 v0`, `ctx.blkCutoff B0 ≤ w`!
        replace hoy : eqv.symm v0 = .ord oy := Sum.inl.inj hoy
        set B0 := (outerRadialParams D cert hmst).blockOf ox
        obtain ⟨ew, hew, hwew⟩ := hbm_w
        have hns0 : 2 ≤ blockSize (outerRadialParams D cert hmst) B0 :=
          blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) B0 ew hew
        have hcut_le_w : ctx.blkCutoff B0 ≤ w := by
          by_contra hlt_cut; push Not at hlt_cut
          have hconn_cut : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B0) (.ord ox) (.ord oy) :=
            outerJoinConnected_mono D cert hmst (fun _ h => lt_of_le_of_lt h hlt_cut) hpath_w
          exact hne_sp (Or.inr ⟨B0, ox, oy, hns0, hox, hoy, rfl, hyB, hconn_cut⟩)
        by_cases hAl : ctx.blkAligned B0
        · -- Aligned block: `ctx.glob_covers_aligned_edge` covers `w` in `globGrid`!
          obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_aligned_edge B0 hAl ew (hwew.symm ▸ hcut_le_w)
          rw [hwew] at hk1 hk2
          let K' := sccLtZ (2 * ctx.globGrid.base k) u0
          have hk_pos := ctx.globGrid.base_pos k
          have hv0_K' : v0 ∈ K' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v0, (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith) u0 v0).mpr (Or.inr ?_)⟩
            rw [hox, hoy]
            exact outerJoinConnected_mono D cert hmst (fun _ h => lt_of_le_of_lt h hk2) hpath_w
          have hex_k : ∃ k' : Fin ctx.globGrid.len,
              ctx.globGrid.base k' ≤ ctx.globGrid.base k ∧
              v0 ∈ sccLtZ (2 * ctx.globGrid.base k') u0 ∧
              ctx.blkCutoff B0 < 2 * ctx.globGrid.base k' :=
            ⟨k, le_refl _, hv0_K', lt_of_le_of_lt hcut_le_w hk2⟩
          let S_k : Finset (Fin ctx.globGrid.len) := Finset.univ.filter fun k' =>
            ctx.globGrid.base k' ≤ ctx.globGrid.base k ∧
            v0 ∈ sccLtZ (2 * ctx.globGrid.base k') u0 ∧
            ctx.blkCutoff B0 < 2 * ctx.globGrid.base k'
          obtain ⟨km, hkm_mem, hkm_min⟩ := S_k.exists_min_image (fun k' => k'.val)
            (by obtain ⟨k', hk'⟩ := hex_k; exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩⟩)
          obtain ⟨hkm_le, hv0_km, hcut_lt_km⟩ := (Finset.mem_filter.mp hkm_mem).2
          have hkm_pos := ctx.globGrid.base_pos km
          let Km := sccLtZ (2 * ctx.globGrid.base km) u0
          have hu0_Km : u0 ∈ Km := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩
          have hact_km : IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base km) (eqv.symm u0) :=
            Or.inr ⟨ox, hox, hAl, hcut_lt_km⟩
          have hKm_sub : Km ⊆ M := fun v hv => by
            refine (hM_iff v).mpr ?_
            rcases (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith) u0 v).mp (Finset.mem_filter.mp hv).2 with hsp | hjoin
            · exact Or.inl hsp
            · exact Or.inr (outerJoinConnected_mono D cert hmst
                (hglob_leM km (hleM_down (hkm_le.trans hk1) hw_leM) ⟨u0, hu0_Km, hact_km⟩) hjoin)
          have hKm_split : ¬ StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < ctx.globGrid.base km) u0 v0 := by
            intro hscc_lt
            have hjoin_lt : OuterJoinConnected D cert hmst (· < ctx.globGrid.base km) (eqv.symm u0) (eqv.symm v0) :=
              ((zeroed_scc_iff_part_or_join D cert hmst ctx hkm_pos u0 v0).mp hscc_lt).resolve_left hne_sp
            rcases outer_join_path_classify D cert hmst ctx (fun h1 h2 => lt_of_le_of_lt h1 h2)
                (eqv.symm u0) (.inl (eqv.symm v0)) hjoin_lt with
              heq_v | ⟨ox', oy', w', hox', hoy', hyB', _, hw'_lt, hbm_w', hpw'⟩ | ⟨k', hk'_lt, hpk', z', hz'_p, hz'_a⟩
            · exact hne_sp (Or.inl (eqv.symm.injective (Sum.inl.inj heq_v).symm))
            · have heq_o := AugState.ord.inj (hox.symm.trans hox'); subst heq_o
              replace hoy' : eqv.symm v0 = .ord oy' := Sum.inl.inj hoy'
              obtain ⟨ew', hew', hwew'⟩ := hbm_w'
              have hcut_le_w' : ctx.blkCutoff B0 ≤ w' := by
                by_contra hlt_c; push Not at hlt_c
                exact hne_sp (Or.inr ⟨B0, ox, oy', hns0, hox, hoy', rfl, hyB',
                  outerJoinConnected_mono D cert hmst (fun _ h => lt_of_le_of_lt h hlt_c) hpw'⟩)
              obtain ⟨k', hk'1, hk'2⟩ := ctx.glob_covers_aligned_edge B0 hAl ew' (hwew'.symm ▸ hcut_le_w')
              rw [hwew'] at hk'1 hk'2
              have hk'_lt_km : k'.val < km.val := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · rw [show k' = km from Fin.ext heq.symm] at hk'1; linarith
                · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos km]
              have hk'_mem : k' ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k',
                (le_of_lt (lt_of_le_of_lt hk'1 hw'_lt)).trans hkm_le,
                Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                  (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith [ctx.globGrid.base_pos k']) u0 v0).mpr
                    (Or.inr (by rw [hox, hoy']; exact outerJoinConnected_mono D cert hmst (fun _ h => lt_of_le_of_lt h hk'2) hpw'))⟩,
                lt_of_le_of_lt hcut_le_w' hk'2⟩
              have := hkm_min k' hk'_mem; omega
            · have hk'_lt_km : k'.val < km.val := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · rw [show k' = km from Fin.ext heq.symm] at hk'_lt; exact lt_irrefl _ hk'_lt
                · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos km]
              rw [hox] at hz'_p
              have hcut_le_k' := (outer_active_overlap_block_bound D cert hmst ctx hns0 rfl hz'_p hz'_a).1
              have hk'_mem : k' ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k',
                (le_of_lt hk'_lt).trans hkm_le,
                Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                  (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith [ctx.globGrid.base_pos k']) u0 v0).mpr (Or.inr hpk')⟩,
                by linarith [ctx.globGrid.base_pos k']⟩
              have := hkm_min k' hk'_mem; omega
          have hKm_in3 : Km ∈ type3Cl := by
            simp only [type3Cl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image]
            exact ⟨km, ⟨u0, rfl⟩, ⟨u0, hu0_Km, hact_km⟩, ⟨u0, hu0_Km, v0, hv0_km, hKm_split⟩⟩
          exact hv0_not (hno_bigger Km (Finset.mem_union_right _ hKm_in3) hu0_Km hKm_sub hv0_km)
        · -- Separate block (`isSepBlk B0`): `ctx.blkCutoff B0 ≤ w < 2^localSteps * ctx.blkCutoff B0` (and `< aU / 2` if `blkHasAtt B0`)!
          have hSep : isSepBlk B0 := ⟨hns0, hAl⟩
          have hw_lt_ls : w < (2 : ℝ) ^ ctx.localSteps * ctx.blkCutoff B0 := hwew ▸ ctx.localSteps_cov B0 hns0 ew
          have ht_pos : 0 < ctx.blkCutoff B0 := ctx.blkCutoff_pos B0 hns0
          have hw_lt_sep : ∀ r : ℕ, w < (2 : ℝ) ^ (r + 1) * ctx.blkCutoff B0 → w < ctx.sepUpper B0 r := by
            intro r hr
            by_cases hAtt : ctx.blkHasAtt B0
            · obtain ⟨_, aU, _, _, _, _, _, hbm_lt, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B0 hns0 hAl hAtt
              rw [hsep_eq r]; exact lt_min hr (hwew ▸ hbm_lt ew)
            · rw [ctx.noAtt_sepUpper B0 hAtt r]; exact hr
          have hex_r : ∃ r : ℕ, r < ctx.localSteps ∧ (2 : ℝ) ^ r * ctx.blkCutoff B0 ≤ w ∧ w < ctx.sepUpper B0 r := by
            have h1 : ∃ r : ℕ, w < (2 : ℝ) ^ (r + 1) * ctx.blkCutoff B0 := by
              refine ⟨ctx.localSteps, lt_trans hw_lt_ls ?_⟩
              have : (2 : ℝ) ^ ctx.localSteps < (2 : ℝ) ^ (ctx.localSteps + 1) := by
                rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) ctx.localSteps]
              exact mul_lt_mul_of_pos_right this ht_pos
            set r := Nat.find h1
            have hr_lt_w : w < (2 : ℝ) ^ (r + 1) * ctx.blkCutoff B0 := Nat.find_spec h1
            have hr_ge : (2 : ℝ) ^ r * ctx.blkCutoff B0 ≤ w := by
              rcases Nat.eq_zero_or_pos r with hr0 | hrpos
              · rw [hr0, pow_zero, one_mul]; exact hcut_le_w
              · have hprev := Nat.find_min h1 (show r - 1 < r by omega)
                push Not at hprev; rwa [show r - 1 + 1 = r by omega] at hprev
            have hr_lt_ls : r < ctx.localSteps := by
              by_contra hge; push Not at hge
              have : (2 : ℝ) ^ ctx.localSteps ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hge
              nlinarith
            exact ⟨r, hr_lt_ls, hr_ge, hw_lt_sep r hr_lt_w⟩
          obtain ⟨r0, hr0_lt, hr0_le, hw_lt_r0⟩ := hex_r
          let S_r : Finset ℕ := (Finset.range ctx.localSteps).filter fun r =>
            r ≤ r0 ∧ v0 ∈ sccLtZ (ctx.sepUpper B0 r) u0
          have hv0_r0 : v0 ∈ sccLtZ (ctx.sepUpper B0 r0) u0 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
              (zeroed_scc_iff_part_or_join D cert hmst ctx (lt_trans hw_pos hw_lt_r0) u0 v0).mpr (Or.inr ?_)⟩
            rw [hox, hoy]
            exact outerJoinConnected_mono D cert hmst (fun _ h => lt_of_le_of_lt h hw_lt_r0) hpath_w
          obtain ⟨rm, hrm_mem, hrm_min⟩ := S_r.exists_min_image id
            ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr0_lt, le_refl _, hv0_r0⟩⟩
          obtain ⟨hrm_rng, hrm_le, hv0_rm⟩ := Finset.mem_filter.mp hrm_mem
          have hrm_lt : rm < ctx.localSteps := Finset.mem_range.mp hrm_rng
          have hrm_h_le_w : (2 : ℝ) ^ rm * ctx.blkCutoff B0 ≤ w := by
            have : (2 : ℝ) ^ rm ≤ (2 : ℝ) ^ r0 := pow_le_pow_right₀ (by norm_num) hrm_le
            nlinarith
          have hrm_h_lt_u : (2 : ℝ) ^ rm * ctx.blkCutoff B0 < ctx.sepUpper B0 rm := by
            by_cases hAtt : ctx.blkHasAtt B0
            · obtain ⟨_, aU, _, _, _, _, _, hbm_lt, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B0 hns0 hAl hAtt
              rw [hsep_eq rm]
              refine lt_min ?_ (lt_of_le_of_lt hrm_h_le_w (hwew ▸ hbm_lt ew))
              rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) rm]
            · rw [ctx.noAtt_sepUpper B0 hAtt rm, pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) rm]
          let Km := sccLtZ (ctx.sepUpper B0 rm) u0
          have hu0_Km : u0 ∈ Km := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩
          have hrm_h_pos : 0 < (2 : ℝ) ^ rm * ctx.blkCutoff B0 := mul_pos (pow_pos (by norm_num) rm) ht_pos
          have hKm_sub : Km ⊆ M := fun v hv => by
            refine (hM_iff v).mpr ?_
            rcases (zeroed_scc_iff_part_or_join D cert hmst ctx (lt_trans hrm_h_pos hrm_h_lt_u) u0 v).mp
                (Finset.mem_filter.mp hv).2 with hsp | hjoin
            · exact Or.inl hsp
            · exact Or.inr (outerJoinConnected_mono D cert hmst
                (hsep_leM B0 ox rm hox rfl hSep (hleM_down hrm_h_le_w hw_leM)) hjoin)
          have hKm_split : ¬ StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < (2 : ℝ) ^ rm * ctx.blkCutoff B0) u0 v0 := by
            intro hscc_lt
            rcases Nat.eq_zero_or_pos rm with hr0 | hrpos
            · rw [hr0, pow_zero, one_mul] at hscc_lt
              have hj := ((zeroed_scc_iff_part_or_join D cert hmst ctx ht_pos u0 v0).mp hscc_lt).resolve_left hne_sp
              rw [hox] at hj
              obtain ⟨ov, hov, hovB⟩ := outerJoinConnected_block_isol D cert hmst
                (fun z hzB th hth => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B0) hzB hth)
                rfl hj
              rw [hov] at hj
              exact hne_sp (Or.inr ⟨B0, ox, ov, hns0, hox, hov, rfl, hovB, hj⟩)
            · have hsep_prev : (2 : ℝ) ^ rm * ctx.blkCutoff B0 ≤ ctx.sepUpper B0 (rm - 1) := by
                have hpow : (2 : ℝ) ^ (rm - 1 + 1) = (2 : ℝ) ^ rm := by congr 1; omega
                by_cases hAtt : ctx.blkHasAtt B0
                · obtain ⟨_, aU, _, _, _, _, _, hbm_lt, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B0 hns0 hAl hAtt
                  rw [hsep_eq (rm - 1), hpow]
                  exact le_min (le_refl _) (le_of_lt (lt_of_le_of_lt hrm_h_le_w (hwew ▸ hbm_lt ew)))
                · rw [ctx.noAtt_sepUpper B0 hAtt (rm - 1), hpow]
              have hv0_prev : v0 ∈ sccLtZ (ctx.sepUpper B0 (rm - 1)) u0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                  stateDirSCC_mono (fun i hi => lt_of_lt_of_le hi hsep_prev) hscc_lt⟩
              have hmem_prev : rm - 1 ∈ S_r :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hv0_prev⟩
              have := hrm_min (rm - 1) hmem_prev; simp only [id_eq] at this; omega
          have hKm_in2 : Km ∈ type2Cl := by
            simp only [type2Cl, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨B0, ?_⟩; rw [if_pos hSep]
            simp only [Finset.mem_biUnion, Finset.mem_range]
            refine ⟨rm, hrm_lt, ?_⟩; rw [if_pos hrm_h_lt_u]
            simp only [Finset.mem_filter, Finset.mem_image]
            refine ⟨⟨ox, Finset.mem_filter.mpr ⟨Finset.mem_univ ox, rfl⟩, ?_⟩,
              ⟨u0, hu0_Km, v0, hv0_rm, hKm_split⟩⟩
            have hux : eqv (.ord ox) = u0 := by rw [← hox]; exact eqv.apply_symm_apply u0
            rw [hux]
          exact hv0_not (hno_bigger Km (Finset.mem_union_left _ hKm_in2) hu0_Km hKm_sub hv0_rm)
      · -- Global-grid path at `k`: choose minimal `km ≤ k` where `v0 ∈ sccLtZ (2 * base km) u0`
        -- AND `∃ u ∈ sccLtZ (2 * base km) u0, IsOuterGlobActive (2 * base km) (eqv.symm u)`!
        let S_k : Finset (Fin ctx.globGrid.len) := Finset.univ.filter fun k' =>
          ctx.globGrid.base k' ≤ ctx.globGrid.base k ∧
          v0 ∈ sccLtZ (2 * ctx.globGrid.base k') u0 ∧
          ∃ u ∈ sccLtZ (2 * ctx.globGrid.base k') u0,
            IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k') (eqv.symm u)
        have hk_pos := ctx.globGrid.base_pos k
        have hk_mem : k ∈ S_k := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_refl _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
              (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith) u0 v0).mpr (Or.inr hpath_k)⟩,
            eqv zact, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith) u0 (eqv zact)).mpr
                (Or.inr (by rw [Equiv.symm_apply_apply]; exact hzact_path))⟩,
            by rw [Equiv.symm_apply_apply]; exact hzact_act⟩
        obtain ⟨km, hkm_mem, hkm_min⟩ := S_k.exists_min_image (fun k' => k'.val) ⟨k, hk_mem⟩
        obtain ⟨hkm_le, hv0_km, hact_km⟩ := (Finset.mem_filter.mp hkm_mem).2
        have hkm_pos := ctx.globGrid.base_pos km
        let Km := sccLtZ (2 * ctx.globGrid.base km) u0
        have hu0_Km : u0 ∈ Km := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩
        have hKm_sub : Km ⊆ M := fun v hv => by
          refine (hM_iff v).mpr ?_
          rcases (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith) u0 v).mp (Finset.mem_filter.mp hv).2 with hsp | hjoin
          · exact Or.inl hsp
          · exact Or.inr (outerJoinConnected_mono D cert hmst
              (hglob_leM km (hleM_down hkm_le hk_leM) hact_km) hjoin)
        by_cases hsplit : ¬ StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < ctx.globGrid.base km) u0 v0
        · have hKm_in3 : Km ∈ type3Cl := by
            simp only [type3Cl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image]
            exact ⟨km, ⟨u0, rfl⟩, hact_km, ⟨u0, hu0_Km, v0, hv0_km, hsplit⟩⟩
          exact hv0_not (hno_bigger Km (Finset.mem_union_right _ hKm_in3) hu0_Km hKm_sub hv0_km)
        · push Not at hsplit
          have hj_lt := ((zeroed_scc_iff_part_or_join D cert hmst ctx hkm_pos u0 v0).mp hsplit).resolve_left hne_sp
          rcases outer_join_path_classify D cert hmst ctx (fun h1 h2 => lt_of_le_of_lt h1 h2)
              (eqv.symm u0) (.inl (eqv.symm v0)) hj_lt with
            heq_v | ⟨ox, oy, w, hox, hoy, hyB, hw_pos, hw_lt, hbm_w, hpw⟩ | ⟨k', hk'_lt, hpk', z', hz'_p, hz'_a⟩
          · exact hne_sp (Or.inl (eqv.symm.injective (Sum.inl.inj heq_v).symm))
          · replace hoy : eqv.symm v0 = .ord oy := Sum.inl.inj hoy
            set B0 := (outerRadialParams D cert hmst).blockOf ox
            obtain ⟨ew, hew, hwew⟩ := hbm_w
            have hns0 : 2 ≤ blockSize (outerRadialParams D cert hmst) B0 :=
              blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) B0 ew hew
            have hcut_le_w : ctx.blkCutoff B0 ≤ w := by
              by_contra hlt_c; push Not at hlt_c
              exact hne_sp (Or.inr ⟨B0, ox, oy, hns0, hox, hoy, rfl, hyB,
                outerJoinConnected_mono D cert hmst (fun _ h => lt_of_le_of_lt h hlt_c) hpw⟩)
            by_cases hAl : ctx.blkAligned B0
            · obtain ⟨k', hk'1, hk'2⟩ := ctx.glob_covers_aligned_edge B0 hAl ew (hwew.symm ▸ hcut_le_w)
              rw [hwew] at hk'1 hk'2
              have hk'_lt_km : k'.val < km.val := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · rw [show k' = km from Fin.ext heq.symm] at hk'1; linarith
                · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos km]
              have hk'_pos := ctx.globGrid.base_pos k'
              have hv0_k' : v0 ∈ sccLtZ (2 * ctx.globGrid.base k') u0 := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                  (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith) u0 v0).mpr (Or.inr ?_)⟩
                rw [hox, hoy]
                exact outerJoinConnected_mono D cert hmst (fun _ h => lt_of_le_of_lt h hk'2) hpw
              have hk'_mem : k' ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k',
                (le_of_lt (lt_of_le_of_lt hk'1 hw_lt)).trans hkm_le, hv0_k',
                u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
                Or.inr ⟨ox, hox, hAl, lt_of_le_of_lt hcut_le_w hk'2⟩⟩
              have := hkm_min k' hk'_mem; omega
            · have hSep : isSepBlk B0 := ⟨hns0, hAl⟩
              have ht_pos : 0 < ctx.blkCutoff B0 := ctx.blkCutoff_pos B0 hns0
              have hw_lt_ls : w < (2 : ℝ) ^ ctx.localSteps * ctx.blkCutoff B0 := hwew ▸ ctx.localSteps_cov B0 hns0 ew
              have hsep_lt_km : ∀ r : ℕ, ctx.sepUpper B0 r < ctx.globGrid.base km := by
                obtain ⟨uact, huact_in, hact_u⟩ := hact_km
                have h2km_pos : 0 < 2 * ctx.globGrid.base km := by linarith
                rcases (zeroed_scc_iff_part_or_join D cert hmst ctx h2km_pos u0 uact).mp (Finset.mem_filter.mp huact_in).2 with hsp_ua | hjoin
                · rcases hsp_ua with rfl | ⟨B', ox', oy', _, h1, h2, h1B, h2B, _⟩
                  · rw [hox] at hact_u
                    exact ((outer_active_overlap_block_bound D cert hmst ctx hns0 rfl Relation.ReflTransGen.refl hact_u).2 hAl).2
                  · have := AugState.ord.inj (hox.symm.trans h1); subst this
                    have := h1B.symm; subst this
                    rw [h2] at hact_u
                    exact ((outer_active_overlap_block_bound D cert hmst ctx hns0 h2B Relation.ReflTransGen.refl hact_u).2 hAl).2
                · rw [hox] at hjoin
                  exact ((outer_active_overlap_block_bound D cert hmst ctx hns0 rfl hjoin hact_u).2 hAl).2
              have hw_lt_sep : ∀ r : ℕ, w < (2 : ℝ) ^ (r + 1) * ctx.blkCutoff B0 → w < ctx.sepUpper B0 r := by
                intro r hr
                by_cases hAtt : ctx.blkHasAtt B0
                · obtain ⟨_, aU, _, _, _, _, _, hbm_lt, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B0 hns0 hAl hAtt
                  rw [hsep_eq r]; exact lt_min hr (hwew ▸ hbm_lt ew)
                · rw [ctx.noAtt_sepUpper B0 hAtt r]; exact hr
              have h1 : ∃ r : ℕ, w < (2 : ℝ) ^ (r + 1) * ctx.blkCutoff B0 := by
                refine ⟨ctx.localSteps, lt_trans hw_lt_ls ?_⟩
                have : (2 : ℝ) ^ ctx.localSteps < (2 : ℝ) ^ (ctx.localSteps + 1) := by
                  rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) ctx.localSteps]
                exact mul_lt_mul_of_pos_right this ht_pos
              set r0 := Nat.find h1
              have hr0_w : w < (2 : ℝ) ^ (r0 + 1) * ctx.blkCutoff B0 := Nat.find_spec h1
              have hr0_ge : (2 : ℝ) ^ r0 * ctx.blkCutoff B0 ≤ w := by
                rcases Nat.eq_zero_or_pos r0 with h0 | hpos
                · rw [h0, pow_zero, one_mul]; exact hcut_le_w
                · have hprev := Nat.find_min h1 (show r0 - 1 < r0 by omega)
                  push Not at hprev; rwa [show r0 - 1 + 1 = r0 by omega] at hprev
              have hr0_lt : r0 < ctx.localSteps := by
                by_contra hge; push Not at hge
                have : (2 : ℝ) ^ ctx.localSteps ≤ (2 : ℝ) ^ r0 := pow_le_pow_right₀ (by norm_num) hge
                nlinarith
              have hw_lt_r0 : w < ctx.sepUpper B0 r0 := hw_lt_sep r0 hr0_w
              have hv0_r0 : v0 ∈ sccLtZ (ctx.sepUpper B0 r0) u0 := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                  (zeroed_scc_iff_part_or_join D cert hmst ctx (lt_trans hw_pos hw_lt_r0) u0 v0).mpr (Or.inr ?_)⟩
                rw [hox, hoy]
                exact outerJoinConnected_mono D cert hmst (fun _ h => lt_of_le_of_lt h hw_lt_r0) hpw
              let S_r : Finset ℕ := (Finset.range ctx.localSteps).filter fun r =>
                r ≤ r0 ∧ v0 ∈ sccLtZ (ctx.sepUpper B0 r) u0
              obtain ⟨rm, hrm_mem, hrm_min⟩ := S_r.exists_min_image id
                ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr0_lt, le_refl _, hv0_r0⟩⟩
              obtain ⟨hrm_rng, hrm_le, hv0_rm⟩ := Finset.mem_filter.mp hrm_mem
              have hrm_lt : rm < ctx.localSteps := Finset.mem_range.mp hrm_rng
              have hrm_h_le_w : (2 : ℝ) ^ rm * ctx.blkCutoff B0 ≤ w := by
                have : (2 : ℝ) ^ rm ≤ (2 : ℝ) ^ r0 := pow_le_pow_right₀ (by norm_num) hrm_le
                nlinarith
              have hrm_h_lt_u : (2 : ℝ) ^ rm * ctx.blkCutoff B0 < ctx.sepUpper B0 rm := by
                by_cases hAtt : ctx.blkHasAtt B0
                · obtain ⟨_, aU, _, _, _, _, _, hbm_lt, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B0 hns0 hAl hAtt
                  rw [hsep_eq rm]
                  refine lt_min ?_ (lt_of_le_of_lt hrm_h_le_w (hwew ▸ hbm_lt ew))
                  rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) rm]
                · rw [ctx.noAtt_sepUpper B0 hAtt rm, pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) rm]
              let K2 := sccLtZ (ctx.sepUpper B0 rm) u0
              have hu0_K2 : u0 ∈ K2 := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩
              have hK2_sub : K2 ⊆ M := fun v hv => hKm_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
                stateDirSCC_mono (fun i hi => lt_trans hi (lt_trans (hsep_lt_km rm) (by linarith)))
                  (Finset.mem_filter.mp hv).2⟩)
              have hK2_split : ¬ StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < (2 : ℝ) ^ rm * ctx.blkCutoff B0) u0 v0 := by
                intro hscc_lt
                rcases Nat.eq_zero_or_pos rm with hr0' | hrpos
                · rw [hr0', pow_zero, one_mul] at hscc_lt
                  have hj := ((zeroed_scc_iff_part_or_join D cert hmst ctx ht_pos u0 v0).mp hscc_lt).resolve_left hne_sp
                  rw [hox] at hj
                  obtain ⟨ov, hov, hovB⟩ := outerJoinConnected_block_isol D cert hmst
                    (fun z hzB th hth => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B0) hzB hth)
                    rfl hj
                  rw [hov] at hj
                  exact hne_sp (Or.inr ⟨B0, ox, ov, hns0, hox, hov, rfl, hovB, hj⟩)
                · have hsep_prev : (2 : ℝ) ^ rm * ctx.blkCutoff B0 ≤ ctx.sepUpper B0 (rm - 1) := by
                    have hpow : (2 : ℝ) ^ (rm - 1 + 1) = (2 : ℝ) ^ rm := by congr 1; omega
                    by_cases hAtt : ctx.blkHasAtt B0
                    · obtain ⟨_, aU, _, _, _, _, _, hbm_lt, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B0 hns0 hAl hAtt
                      rw [hsep_eq (rm - 1), hpow]
                      exact le_min (le_refl _) (le_of_lt (lt_of_le_of_lt hrm_h_le_w (hwew ▸ hbm_lt ew)))
                    · rw [ctx.noAtt_sepUpper B0 hAtt (rm - 1), hpow]
                  have hv0_prev : v0 ∈ sccLtZ (ctx.sepUpper B0 (rm - 1)) u0 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                      stateDirSCC_mono (fun i hi => lt_of_lt_of_le hi hsep_prev) hscc_lt⟩
                  have := hrm_min (rm - 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hv0_prev⟩)
                  simp only [id_eq] at this; omega
              have hK2_in2 : K2 ∈ type2Cl := by
                simp only [type2Cl, Finset.mem_biUnion, Finset.mem_univ, true_and]
                refine ⟨B0, ?_⟩; rw [if_pos hSep]
                simp only [Finset.mem_biUnion, Finset.mem_range]
                refine ⟨rm, hrm_lt, ?_⟩; rw [if_pos hrm_h_lt_u]
                simp only [Finset.mem_filter, Finset.mem_image]
                refine ⟨⟨ox, Finset.mem_filter.mpr ⟨Finset.mem_univ ox, rfl⟩, ?_⟩,
                  ⟨u0, hu0_K2, v0, hv0_rm, hK2_split⟩⟩
                have hux : eqv (.ord ox) = u0 := by rw [← hox]; exact eqv.apply_symm_apply u0
                rw [hux]
              exact hv0_not (hno_bigger K2 (Finset.mem_union_left _ hK2_in2) hu0_K2 hK2_sub hv0_rm)
          · have hk'_lt_km : k'.val < km.val := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with heq | hlt
              · rw [show k' = km from Fin.ext heq.symm] at hk'_lt; exact lt_irrefl _ hk'_lt
              · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos km]
            have hk'_pos := ctx.globGrid.base_pos k'
            have hk'_mem : k' ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ k',
              (le_of_lt hk'_lt).trans hkm_le,
              Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith) u0 v0).mpr (Or.inr hpk')⟩,
              eqv z', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (zeroed_scc_iff_part_or_join D cert hmst ctx (by linarith) u0 (eqv z')).mpr
                  (Or.inr (by rw [Equiv.symm_apply_apply]; exact hz'_p))⟩,
              by rw [Equiv.symm_apply_apply]; exact hz'_a⟩
            have := hkm_min k' hk'_mem; omega
  -- Assemble the `PartitionLaminarSpec DS` and invoke `buildLaminarPartitionHierarchy`!
  refine buildLaminarPartitionHierarchy
    { numParts := outerNumParts D cert hmst ctx
      partOf := outerPartOf D cert hmst ctx
      partOf_surj := outerPartOf_surj D cert hmst ctx
      isAtom := outerIsAtom D cert hmst ctx
      singleton_unique := fun p hs _ _ hu hv => outerPart_singleton_unique D cert hmst ctx p hs hu hv
      atomCutoff := outerAtomCutoff D cert hmst ctx
      atom := outerAtom D cert hmst ctx
      atomEquiv := fun p _ => outerAtomVertEquiv D cert hmst ctx p
      atom_proj_eq := fun p hp x => by
        change DS.proj x.1 = DS.proj ((outerAtomVertEquiv D cert hmst ctx p).symm (outerAtomVertEquiv D cert hmst ctx p x)).1
        rw [Equiv.symm_apply_apply]
      atom_internal_arc_ge := outerAtom_internal_arc_ge D cert hmst ctx
      atom_edges_sum_le := outerAtom_edges_sum_le D cert hmst ctx
      clusters := allClusters
      nonempty_mem := hall_nonempty
      partSet_mem := fun p => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
      cluster_is_partUnion := hall_partUnion
      laminar := hlaminar
      height := heightFn
      height_pos := fun C hC hmul => (hcanon_lc C (hmem_nonLeaf_of_multi C hC hmul)).1
      height_mono := fun A hA B hB hmul hAB => by
        have hAnl := hmem_nonLeaf_of_multi A hA hmul
        obtain ⟨x, hx, y, hy, hne⟩ := hmul
        have hBnl := hmem_nonLeaf_of_multi B hB ⟨x, hAB.1 hx, y, hAB.1 hy, hne⟩
        exact le_of_lt (hnest_order hAnl hBnl hAB).1
      atom_cutoff_le := hatom_cutoff_le
      subclusters_lt_scc := fun C hC hmul x hxC y hyC => by
        have hC_nl := hmem_nonLeaf_of_multi C hC hmul
        have hlcC := hcanon_lc C hC_nl
        constructor
        · rintro ⟨M, hM_cl, hMC, hxM, hyM⟩
          by_cases hsp : SameOuterPart D cert hmst ctx x y
          · exact hpart_orig_scc_of_mem hC_nl hxC hsp
          · have hM_nl : M ∈ nonLeafCl := hmem_nonLeaf_of_multi M hM_cl
              ⟨x, hxM, y, hyM, fun h => hsp ((outerPartOf_eq_iff D cert hmst ctx x y).mp h)⟩
            have hlcM := hcanon_lc M hM_nl
            have huM_le := (hnest_order hM_nl hC_nl hMC).2
            have hz_scc : StateDirSCC DS (fun i => zeroedOuterLen D cert hmst ctx i < heightFn C) x y :=
              stateDirSCC_mono (fun i hi => lt_of_lt_of_le hi huM_le) ((hlcM.2.2.2.1 x hxM y).mp hyM)
            exact (zeroed_outer_scc_iff_orig D cert hmst ctx hlcC.1 hsp).mp hz_scc
        · intro hscc_orig
          let M := sccLtZ (heightFn C) x
          have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ x, stateDirSCC_refl DS _ x⟩
          have hyM : y ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
            stateDirSCC_mono (fun i hi => lt_of_le_of_lt (zeroedOuterLen_le D cert hmst ctx i) hi) hscc_orig⟩
          have hM_cl : M ∈ allClusters := hcomplete M x hxM (Or.inl ⟨C, hC_nl, rfl, hxC⟩)
          have hM_sub : M ⊆ C := fun v hv =>
            (hlcC.2.2.2.1 x hxC v).mpr (stateDirSCC_mono (fun i hi => lt_trans hi hlcC.2.1) (Finset.mem_filter.mp hv).2)
          have hM_ne : M ≠ C := by
            intro hMC
            obtain ⟨a, haC, b, hbC, hnscc⟩ := hlcC.2.2.2.2
            rw [← hMC] at haC hbC
            exact hnscc (stateDirSCC_trans (stateDirSCC_symm (Finset.mem_filter.mp haC).2) (Finset.mem_filter.mp hbC).2)
          exact ⟨M, hM_cl, Finset.ssubset_iff_subset_ne.mpr ⟨hM_sub, hM_ne⟩, hxM, hyM⟩
      cluster_conn_scc := fun C hC hmul => by
        have hC_nl := hmem_nonLeaf_of_multi C hC hmul
        have hlcC := hcanon_lc C hC_nl
        refine ⟨fun i => DS.len i < upperFn C, fun i hi => le_of_lt (lt_of_lt_of_le hi hlcC.2.2.1), fun x hxC y => ?_⟩
        rw [hlcC.2.2.2.1 x hxC y]
        by_cases hsp : SameOuterPart D cert hmst ctx x y
        · constructor
          · intro _; exact stateDirSCC_mono (fun i hi => lt_trans hi hlcC.2.1) (hpart_orig_scc_of_mem hC_nl hxC hsp)
          · intro _; exact sameOuterPart_implies_zeroed_scc D cert hmst ctx (lt_trans hlcC.1 hlcC.2.1) hsp
        · exact zeroed_outer_scc_iff_orig D cert hmst ctx (lt_trans hlcC.1 hlcC.2.1) hsp
      roots_global_scc := fun x y => by
        constructor
        · rintro ⟨R, hR_cl, hxR, hyR⟩
          by_cases hsp : SameOuterPart D cert hmst ctx x y
          · by_cases hxy : x = y
            · subst hxy; exact stateDirSCC_refl DS _ x
            · rcases hsp with rfl | ⟨B, ox, oy, hns, hux, hvy, _, _, hconn⟩
              · exact stateDirSCC_refl DS _ x
              · have hcut_pos := ctx.blkCutoff_pos B hns
                have h1 := (outerStateGraph_scc_iff_join D cert hmst hcut_pos (fun h1 h2 => lt_of_le_of_lt h1 h2) x y).mpr
                  (by rw [hux, hvy]; exact hconn)
                exact stateDirSCC_mono (fun _ _ => trivial) h1
          · have hR_nl := hmem_nonLeaf_of_multi R hR_cl ⟨x, hxR, y, hyR, fun h => hsp ((outerPartOf_eq_iff D cert hmst ctx x y).mp h)⟩
            have hlcR := hcanon_lc R hR_nl
            have h1 := (zeroed_outer_scc_iff_orig D cert hmst ctx (lt_trans hlcR.1 hlcR.2.1) hsp).mp ((hlcR.2.2.2.1 x hxR y).mp hyR)
            exact stateDirSCC_mono (fun _ _ => trivial) h1
        · intro hscc
          let M := sccAll x
          have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ x, stateDirSCC_refl DS _ x⟩
          have hyM : y ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hscc⟩
          exact ⟨M, hcomplete M x hxM (Or.inr rfl), hxM, hyM⟩ }

theorem outerPartitionHierarchy_c0 : (outerPartitionHierarchy D cert hmst ctx).c0 = 2 := rfl

end OuterPartitionHierarchy

end SSSP.Outer
