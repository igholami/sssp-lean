import SSSP.Local.SubstitutionAtoms

/-! # Lemma 5.13 (`lem:cap`): `capLocalHierarchy` and its recorded-work bound. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation

section CapLocalHierarchy

/-- **Lemma 5.13 (`lem:cap`)**: Construct the capped ordered hierarchy for a replaceable atom
`atom : ReplaceableAtom phys c` given `res : LocalHierarchyResult atom.graph`, in `O(m + k)` ops. -/
noncomputable def capLocalHierarchy {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (res : LocalHierarchyResult atom.graph) :
    Comp (CappedAtomHierarchy atom) := by
  classical
  let Dp := atomStateGraph atom res
  let H0 := res.H
  let retained : Fin H0.K → Prop := fun u => H0.isInternal u = false ∨ H0.height u < c
  -- Traced retained flags (one comparison per node); every decision on `retained` reads them.
  let flagsRun := buildRetainedFlags H0 c
  let retF : Fin H0.K → Bool := flagsRun.val
  have hretF : ∀ u, retF u = true ↔ retained u := fun u => by
    change (buildRetainedFlags H0 c).val u = true ↔ _
    rw [buildRetainedFlags_val]; exact retainedFlagSpec_iff H0 c u
  letI hretDec : DecidablePred retained := fun u => decidable_of_iff _ (hretF u)
  have hret_down : ∀ u p : Fin H0.K, H0.parent u = some p → retained p → retained u := by
    intro u p hp hretp
    by_cases hu : H0.isInternal u = true
    · right
      have hp_int : H0.isInternal p = true := by
        rw [H0.isInternal_iff]; rintro ⟨x, rfl⟩; exact H0.leaf_is_leaf x u hp
      rcases hretp with hpf | hplt
      · rw [hp_int] at hpf; cases hpf
      · exact lt_of_le_of_lt (H0.height_mono u p hu hp) hplt
    · exact Or.inl (Bool.eq_false_iff.mpr hu)
  have hret_anc_down : ∀ a u : Fin H0.K, ParentAnc H0.parent a u → retained a → retained u := by
    intro a u h ha
    induction h with
    | refl => exact ha
    | tail _ hbc ih => exact hret_down _ _ hbc ih
  have hleaf_ret : ∀ x : Fin Dp.N, retained (H0.leaf x) := fun x => Or.inl (by
    cases hi : H0.isInternal (H0.leaf x)
    · rfl
    · exfalso; exact ((H0.isInternal_iff _).mp hi) ⟨x, rfl⟩)
  let isMaxRet : Fin H0.K → Prop := fun u =>
    retained u ∧ ∀ p : Fin H0.K, H0.parent u = some p → ¬ retained p
  let maxRetSet : Finset (Fin H0.K) := Finset.univ.filter isMaxRet
  -- Traced maximal retained ancestors (parent-first pass).
  let marrRun := buildMaxRetAnc H0 retF
  have hmarr : marrRun.val = maxRetAncOf H0 retained := buildMaxRetAnc_val H0 retF retained hretF
  let maxRetAnc : Fin H0.K → Fin H0.K := marrRun.val
  have hmra_none : ∀ u, H0.parent u = none → maxRetAnc u = u := fun u hu => by
    change marrRun.val u = u
    rw [hmarr]; exact maxRetAncOf_none H0 retained u hu
  have hmra_some : ∀ u p, H0.parent u = some p →
      maxRetAnc u = if retained p then maxRetAnc p else u := fun u p hu => by
    change marrRun.val u = if retained p then marrRun.val p else u
    rw [hmarr]; exact maxRetAncOf_some H0 retained u p hu
  have hmaxRetAnc_spec : ∀ u : Fin H0.K, retained u →
      isMaxRet (maxRetAnc u) ∧ ParentAnc H0.parent (maxRetAnc u) u := by
    intro u hu
    have hgen : ∀ d (v : Fin H0.K), H0.depth v = d → retained v →
        isMaxRet (maxRetAnc v) ∧ ParentAnc H0.parent (maxRetAnc v) v := by
      intro d
      induction d with
      | zero =>
        intro v hd hv
        cases hp : H0.parent v with
        | none =>
          rw [hmra_none v hp]
          exact ⟨⟨hv, fun _ h => by rw [hp] at h; cases h⟩, Relation.ReflTransGen.refl⟩
        | some p => have := H0.depth_child v p hp; omega
      | succ d ih =>
        intro v hd hv
        cases hp : H0.parent v with
        | none => have := H0.depth_root v hp; omega
        | some p =>
          rw [hmra_some v p hp]
          split_ifs with hretp
          · obtain ⟨hm, ha⟩ := ih p (by have := H0.depth_child v p hp; omega) hretp
            exact ⟨hm, Relation.ReflTransGen.tail ha hp⟩
          · exact ⟨⟨hv, fun p'' hp'' => by rw [hp] at hp''; cases hp''; exact hretp⟩,
              Relation.ReflTransGen.refl⟩
    exact hgen _ u rfl hu
  have hmaxRetAnc_eq_of_parent : ∀ {u p : Fin H0.K}, H0.parent u = some p → retained p →
      maxRetAnc u = maxRetAnc p := by
    intro u p hp hretp
    rw [hmra_some u p hp, if_pos hretp]
  have hmaxRetAnc_self : ∀ {u : Fin H0.K}, isMaxRet u → maxRetAnc u = u := by
    intro u ⟨_, hno⟩
    cases hp : H0.parent u with
    | none => exact hmra_none u hp
    | some p => rw [hmra_some u p hp, if_neg (hno p hp)]
  have hmaxRetAnc_eq_of_anc : ∀ {m u : Fin H0.K}, isMaxRet m → ParentAnc H0.parent m u →
      maxRetAnc u = m := by
    intro m u hm hanc
    induction hanc with
    | refl => exact hmaxRetAnc_self hm
    | @tail b c hmb hbc ih =>
      have hretb : retained b := hret_anc_down m b hmb hm.1
      rw [hmaxRetAnc_eq_of_parent hbc hretb, ih]
  have hmaxRet_ne : maxRetSet.Nonempty := by
    let x0 : Fin Dp.N := res.nativeEntry ⟨0, atom.graph.n_pos⟩
    exact ⟨maxRetAnc (H0.leaf x0), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmaxRetAnc_spec (H0.leaf x0) (hleaf_ret x0)).1⟩⟩
  let zeroF : Fin Dp.N → PhysLink Dp := fun x =>
      { x := x
        y := res.nativeEntry (res.D.proj x)
        weight := 0
        weight_nonneg := le_refl 0
        certified := by
          change phys.dist (atom.proj (res.D.proj x))
            (atom.proj (res.D.proj (res.nativeEntry (res.D.proj x)))) ≤ _
          rw [res.nativeEntry_proj, phys.dist_self] }
  -- Traced zero-length links (one per state) and tree links (scan of the atom's edge list).
  let zeroRun := mapTraced zeroF (List.finRange Dp.N)
  let zeroLinks : List (PhysLink Dp) := zeroRun.val
  have hzero_mem : ∀ x, zeroF x ∈ zeroLinks := fun x => by
    change zeroF x ∈ (mapTraced zeroF (List.finRange Dp.N)).val
    rw [mapTraced_val]; exact List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩
  let treeF : Fin atom.graph.m → PhysLink Dp := fun e =>
      { x := res.nativeEntry (atom.graph.u e)
        y := res.nativeEntry (atom.graph.v e)
        weight := atom.graph.w e
        weight_nonneg := atom.graph.w_nonneg e
        certified := by
          change phys.dist (atom.proj (res.D.proj (res.nativeEntry _)))
            (atom.proj (res.D.proj (res.nativeEntry _))) ≤ _
          rw [res.nativeEntry_proj, res.nativeEntry_proj]
          exact atom.edge_feasible e }
  let treeEdgesRun := filterTraced (fun e => decide (e ∈ atom.spanTree.edges)) (List.finRange atom.graph.m)
  let treeRun := mapTraced treeF treeEdgesRun.val
  let treeLinks : List (PhysLink Dp) := treeRun.val
  have htree_mem_iff : ∀ lk, lk ∈ treeLinks ↔ ∃ e ∈ atom.spanTree.edges, treeF e = lk := fun lk => by
    change lk ∈ (mapTraced treeF (filterTraced _ (List.finRange atom.graph.m)).val).val ↔ _
    rw [mapTraced_val, filterTraced_val]
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have htree_mem : ∀ e ∈ atom.spanTree.edges, treeF e ∈ treeLinks := fun e he =>
    (htree_mem_iff _).mpr ⟨e, he, rfl⟩
  let addedLinks : List (PhysLink Dp) := zeroLinks ++ treeLinks
  have hadded_lt : ∀ lk ∈ addedLinks, lk.weight < 2 * c := by
    intro lk hlk
    rcases List.mem_append.mp hlk with hz | ht
    · have hz' : lk ∈ (mapTraced zeroF (List.finRange Dp.N)).val := hz
      rw [mapTraced_val] at hz'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz'; linarith [atom.c_pos]
    · obtain ⟨e, he, rfl⟩ := (htree_mem_iff lk).mp ht
      exact atom.spanTree_lt_two_c e he
  let liftedOldLinks : List (PhysLink Dp) := H0.links.map (liftAtomPhysLink atom res)
  -- Dense numbering of the retained nodes plus one new root (stored packing).
  let RetNode := { u : Fin H0.K // retained u }
  let NewNode := RetNode ⊕ Unit
  let retListRun := filterTraced retF (List.finRange H0.K)
  have hretNodup : retListRun.val.Nodup := by
    change (filterTraced retF (List.finRange H0.K)).val.Nodup
    rw [filterTraced_val]; exact (List.nodup_finRange _).filter _
  have hretMem : ∀ u, u ∈ retListRun.val ↔ retained u := fun u => by
    change u ∈ (filterTraced retF (List.finRange H0.K)).val ↔ _
    rw [filterTraced_val]
    simp only [List.mem_filter, List.mem_finRange, true_and]; exact hretF u
  let packRun := packVertices retListRun.val hretNodup
  let K' : ℕ := packRun.val.inverse.size + 1
  let eqvN : NewNode ≃ Fin K' := retNodeEquiv retained hretMem hretNodup packRun.val
  let toN : NewNode → Fin K' := eqvN
  let fromN : Fin K' → NewNode := eqvN.symm
  let newRoot : Fin K' := toN (Sum.inr ())
  -- Light quotient between maximal retained subtrees and its stored topological ranks.
  let idxN : Fin H0.K → Fin K' := fun a =>
    if h : retF a = true then toN (Sum.inl ⟨a, (hretF a).mp h⟩) else newRoot
  let arcsRun := collectRootChildArcs H0 c maxRetAnc id (List.finRange res.D.M)
  let graphRun := buildDirectedGraph (n := H0.K) Prod.fst Prod.snd arcsRun.val
  let rankRun := buildTopoRanksOpt graphRun.val
  let rankN : Fin K' → ℕ := fun ch =>
    match fromN ch with
    | Sum.inr () => 0
    | Sum.inl y => rankRun.val y.1
  -- Traced case decision and root search.
  let cntRun := countMaxRetained H0 retF (List.finRange H0.K)
  have hcnt : cntRun.val = maxRetSet.card := countMaxRetained_eq_card H0 retF retained hretF
  let rootRun := findRootTraced H0 (List.finRange H0.K)
  let cappedData : { HR : (H : OrderedHierarchy Dp) × Fin H.K //
      HR.1.c0 = 2 ∧
      (∀ r a : Fin HR.1.K, HR.1.parent r = none → HR.1.isAnc a r → a = r) ∧
      HR.1.parent HR.2 = none ∧ (∀ u, HR.1.rootOf u = HR.2) ∧
      (∀ u, HR.1.isInternal u = true → HR.1.height u ≤ c) ∧
      (∀ lk ∈ addedLinks, lk ∈ HR.1.links) } := by
    by_cases h2' : 2 ≤ cntRun.val
    · -- Case 2: Add ONE new root `Sum.inr ()` of height `c` above all maximal retained nodes.
      have h2 : 2 ≤ maxRetSet.card := hcnt ▸ h2'
      let parentN : Fin K' → Option (Fin K') := fun w =>
        match fromN w with
        | Sum.inr () => none
        | Sum.inl y =>
          match H0.parent y.1 with
          | none => some newRoot
          | some p => if hp : retained p then some (toN (Sum.inl ⟨p, hp⟩)) else some newRoot
      have hparent_newRoot : parentN newRoot = none := by
        dsimp only [parentN, newRoot, fromN, toN]; rw [Equiv.symm_apply_apply]
      let depthN : Fin K' → ℕ := fun w =>
        match fromN w with
        | Sum.inr () => 0
        | Sum.inl y => H0.depth y.1 - H0.depth (maxRetAnc y.1) + 1
      have hdepth_rootN : ∀ w, parentN w = none → depthN w = 0 := by
        intro w hw; dsimp only [parentN, depthN] at hw ⊢
        cases h : fromN w with
        | inr _ => rfl
        | inl x =>
          rw [h] at hw; dsimp only at hw
          cases hp : H0.parent x.1 with
          | none => rw [hp] at hw; cases hw
          | some p => rw [hp] at hw; dsimp only at hw; split_ifs at hw <;> cases hw
      have hdepth_childN : ∀ w par, parentN w = some par → depthN w = depthN par + 1 := by
        intro w par hw; dsimp only [parentN, depthN] at hw ⊢
        cases h : fromN w with
        | inr _ => rw [h] at hw; cases hw
        | inl x =>
          rw [h] at hw; dsimp only at hw
          cases hp : H0.parent x.1 with
          | none =>
            rw [hp] at hw; dsimp only at hw
            have hpar : par = newRoot := (Option.some.inj hw).symm
            subst hpar
            have hmr : maxRetAnc x.1 = x.1 :=
              hmaxRetAnc_self ⟨x.2, fun _ h' => by rw [hp] at h'; cases h'⟩
            simp [newRoot, toN, fromN, hmr]
          | some p =>
            rw [hp] at hw; dsimp only at hw
            split_ifs at hw with hretp
            · have hpar : par = toN (Sum.inl ⟨p, hretp⟩) := (Option.some.inj hw).symm
              subst hpar
              simp only [fromN, toN, Equiv.symm_apply_apply]
              rw [hmaxRetAnc_eq_of_parent hp hretp]
              have hd1 := H0.depth_child x.1 p hp
              have hd2 := parentAnc_depth_le H0 (hmaxRetAnc_spec p hretp).2
              omega
            · have hpar : par = newRoot := (Option.some.inj hw).symm
              subst hpar
              have hmr : maxRetAnc x.1 = x.1 :=
                hmaxRetAnc_self ⟨x.2, fun p' hp' => by rw [hp] at hp'; cases hp'; exact hretp⟩
              simp [newRoot, toN, fromN, hmr]
      let leafN : Fin Dp.N → Fin K' := fun x => toN (Sum.inl ⟨H0.leaf x, hleaf_ret x⟩)
      have hleaf_injN : Function.Injective leafN := fun x y hxy =>
        H0.leaf_inj (congrArg Subtype.val (Sum.inl.inj (eqvN.injective hxy)))
      have hleaf_is_leafN : ∀ x w, parentN w ≠ some (leafN x) := by
        intro x w hw; dsimp only [parentN, leafN] at hw
        cases h : fromN w with
        | inr _ => rw [h] at hw; cases hw
        | inl y =>
          rw [h] at hw; dsimp only at hw
          cases hp : H0.parent y.1 with
          | none =>
            rw [hp] at hw; dsimp only at hw; have := eqvN.injective (Option.some.inj hw); cases this
          | some p =>
            rw [hp] at hw; dsimp only at hw
            split_ifs at hw with hretp
            · have h1 : p = H0.leaf x := congrArg (Subtype.val : RetNode → Fin H0.K) (Sum.inl.inj (eqvN.injective (Option.some.inj hw)))
              rw [h1] at hp; exact H0.leaf_is_leaf x y.1 hp
            · have := eqvN.injective (Option.some.inj hw); cases this
      let isIntN : Fin K' → Bool := fun w =>
        match fromN w with
        | Sum.inr () => true
        | Sum.inl y => H0.isInternal y.1
      have hisInt_iffN : ∀ w, isIntN w = true ↔ w ∉ Set.range leafN := by
        intro w; dsimp only [isIntN, leafN]
        cases h : fromN w with
        | inr _ =>
          simp only [true_iff, Set.mem_range, not_exists]
          intro x hx; have := congrArg fromN hx; rw [h] at this; simp [fromN, toN] at this
        | inl y =>
          rw [H0.isInternal_iff]
          simp only [Set.mem_range, not_exists]
          constructor
          · intro hnot x hx
            have h1 := congrArg fromN hx; rw [h] at h1
            dsimp only [fromN, toN] at h1; rw [Equiv.symm_apply_apply] at h1
            exact hnot x (congrArg (Subtype.val : RetNode → Fin H0.K) (Sum.inl.inj h1))
          · intro hnot x hx
            exact hnot x (eqvN.symm.injective (by simp [fromN, toN, h, Subtype.ext_iff, hx]))
      have hdeg2N : ∀ w, isIntN w = true →
          2 ≤ (Finset.univ.filter fun ch : Fin K' => parentN ch = some w).card := by
        intro w hw
        cases h : fromN w with
        | inr _ =>
          have hw_eq : w = newRoot := eqvN.symm.injective (by simp [fromN, toN, newRoot, h])
          subst hw_eq
          let f : { m : Fin H0.K // isMaxRet m } → Fin K' := fun m => toN (Sum.inl ⟨m.1, m.2.1⟩)
          have hfinj : Function.Injective f := fun a b hab => by
            have h1 := Sum.inl.inj (eqvN.injective hab)
            exact Subtype.ext (congrArg (Subtype.val : RetNode → Fin H0.K) h1)
          have hf_sub : (Finset.univ : Finset { m : Fin H0.K // isMaxRet m }).image f ⊆
              Finset.univ.filter fun ch : Fin K' => parentN ch = some newRoot := by
            intro ch hch
            obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hch
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [parentN, f, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only
            have hno := hm.2
            cases hp : H0.parent m with
            | none => rfl
            | some p => simp [hno p hp]
          calc 2 ≤ maxRetSet.card := h2
            _ = Fintype.card { m : Fin H0.K // isMaxRet m } := by rw [Fintype.card_subtype]
            _ = ((Finset.univ : Finset { m : Fin H0.K // isMaxRet m }).image f).card := by
                rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
            _ ≤ _ := Finset.card_le_card hf_sub
        | inl y =>
          have hy_int : H0.isInternal y.1 = true := by simpa [isIntN, h] using hw
          have hdeg0 := H0.internal_deg_ge_two y.1 hy_int
          let f : { ch : Fin H0.K // H0.parent ch = some y.1 } → Fin K' :=
            fun ch => toN (Sum.inl ⟨ch.1, hret_down ch.1 y.1 ch.2 y.2⟩)
          have hfinj : Function.Injective f := fun a b hab => by
            have h1 := Sum.inl.inj (eqvN.injective hab)
            exact Subtype.ext (congrArg (Subtype.val : RetNode → Fin H0.K) h1)
          have hf_sub : (Finset.univ : Finset { ch : Fin H0.K // H0.parent ch = some y.1 }).image f ⊆
              Finset.univ.filter fun ch : Fin K' => parentN ch = some w := by
            intro ch hch
            obtain ⟨⟨c0, hc0⟩, _, rfl⟩ := Finset.mem_image.mp hch
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [parentN, f, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only
            rw [hc0]; dsimp only; rw [dif_pos y.2]
            congr 1; exact eqvN.symm.injective (by simp [fromN, toN, h])
          calc 2 ≤ (Finset.univ.filter fun c0 : Fin H0.K => H0.parent c0 = some y.1).card := hdeg0
            _ = Fintype.card { ch : Fin H0.K // H0.parent ch = some y.1 } := by rw [Fintype.card_subtype]
            _ = ((Finset.univ : Finset { ch : Fin H0.K // H0.parent ch = some y.1 }).image f).card := by
                rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
            _ ≤ _ := Finset.card_le_card hf_sub
      let heightN : Fin K' → ℝ := fun w =>
        match fromN w with
        | Sum.inr () => c
        | Sum.inl y => H0.height y.1
      have hheight_posN : ∀ w, isIntN w = true → 0 < heightN w := by
        intro w hw; dsimp only [isIntN, heightN] at hw ⊢
        cases h : fromN w with
        | inr _ => exact atom.c_pos
        | inl y => rw [h] at hw; dsimp only at hw; exact H0.height_pos y.1 hw
      have hheight_le_cN : ∀ w, isIntN w = true → heightN w ≤ c := by
        intro w hw; dsimp only [isIntN, heightN] at hw ⊢
        cases h : fromN w with
        | inr _ => exact le_refl c
        | inl y =>
          rw [h] at hw; dsimp only at hw
          rcases y.2 with hf | hlt
          · rw [hw] at hf; cases hf
          · exact le_of_lt hlt
      have hheight_monoN : ∀ w par, isIntN w = true → parentN w = some par → heightN w ≤ heightN par := by
        intro w par hw hpar
        dsimp only [parentN] at hpar
        cases h : fromN w with
        | inr _ => rw [h] at hpar; cases hpar
        | inl y =>
          rw [h] at hpar; dsimp only at hpar
          have hy_int : H0.isInternal y.1 = true := by simpa [isIntN, h] using hw
          cases hp : H0.parent y.1 with
          | none =>
            rw [hp] at hpar; dsimp only at hpar
            have heq : par = newRoot := (Option.some.inj hpar).symm
            subst heq
            have hle := hheight_le_cN w hw
            simpa [heightN, newRoot, fromN, toN] using hle
          | some p =>
            rw [hp] at hpar; dsimp only at hpar
            split_ifs at hpar with hretp
            · have heq : par = toN (Sum.inl ⟨p, hretp⟩) := (Option.some.inj hpar).symm
              subst heq
              dsimp only [heightN]; rw [h]; simp only [fromN, toN, Equiv.symm_apply_apply]
              exact H0.height_mono y.1 p hy_int hp
            · have heq : par = newRoot := (Option.some.inj hpar).symm
              subst heq
              have hle := hheight_le_cN w hw
              simpa [heightN, newRoot, fromN, toN] using hle
      let isAncN : Fin K' → Fin K' → Prop := ParentAnc parentN
      have hisAnc_reflN : ∀ w, isAncN w w := fun _ => Relation.ReflTransGen.refl
      have hisAnc_parentN : ∀ w par, parentN w = some par → ∀ a, isAncN a w ↔ a = w ∨ isAncN a par := by
        intro w par hpar a
        constructor
        · intro h
          cases h with
          | refl => exact Or.inl rfl
          | @tail b _ hab hbw =>
            rw [hpar] at hbw; have hbp : b = par := Option.some.inj hbw.symm
            exact Or.inr (hbp ▸ hab)
        · rintro (rfl | hap)
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.tail hap hpar
      have hisAnc_rootN : ∀ r a : Fin K', parentN r = none → isAncN a r → a = r := by
        intro r a hr h
        cases h with
        | refl => rfl
        | @tail b _ _ hbr => rw [hr] at hbr; cases hbr
      have hisAncN_to_H0 : ∀ (a u : RetNode),
          isAncN (toN (Sum.inl a)) (toN (Sum.inl u)) → ParentAnc H0.parent a.1 u.1 := by
        intro a u h
        have hgen : ∀ x y : Fin K', ParentAnc parentN x y →
            ∀ (a' u' : RetNode), x = toN (Sum.inl a') → y = toN (Sum.inl u') →
              ParentAnc H0.parent a'.1 u'.1 := by
          intro x y hxy
          induction hxy with
          | refl =>
            intro a' u' hx hy
            have heq := eqvN.injective (hx.symm.trans hy); cases heq; exact Relation.ReflTransGen.refl
          | @tail b c hxb hbc ih =>
            intro a' u' hx hc
            subst hx; subst hc
            dsimp only [parentN, fromN, toN] at hbc
            rw [Equiv.symm_apply_apply] at hbc; dsimp only at hbc
            cases hp : H0.parent u'.1 with
            | none =>
              rw [hp] at hbc; dsimp only at hbc
              have hb : b = newRoot := (Option.some.inj hbc).symm
              subst hb
              have hne : toN (Sum.inl a') ≠ newRoot := fun he => by cases eqvN.injective he
              exact absurd (hisAnc_rootN newRoot _ hparent_newRoot hxb) hne
            | some p =>
              rw [hp] at hbc; dsimp only at hbc
              split_ifs at hbc with hretp
              · have hb : b = toN (Sum.inl ⟨p, hretp⟩) := (Option.some.inj hbc).symm
                exact Relation.ReflTransGen.tail (ih a' ⟨p, hretp⟩ rfl hb) hp
              · have hb : b = newRoot := (Option.some.inj hbc).symm
                subst hb
                have hne : toN (Sum.inl a') ≠ newRoot := fun he => by cases eqvN.injective he
                exact absurd (hisAnc_rootN newRoot _ hparent_newRoot hxb) hne
        exact hgen _ _ h a u rfl rfl
      have hH0_to_isAncN : ∀ (a u : RetNode),
          ParentAnc H0.parent a.1 u.1 → isAncN (toN (Sum.inl a)) (toN (Sum.inl u)) := by
        intro a u h
        have hgen : ∀ x y : Fin H0.K, ParentAnc H0.parent x y →
            ∀ (hx : retained x) (hy : retained y),
              isAncN (toN (Sum.inl ⟨x, hx⟩)) (toN (Sum.inl ⟨y, hy⟩)) := by
          intro x y hxy
          induction hxy with
          | refl => intro _ _; exact Relation.ReflTransGen.refl
          | @tail b d hxb hbd ih =>
            intro hx hd
            have hb : retained b := hret_anc_down x b hxb hx
            have hpar : parentN (toN (Sum.inl ⟨d, hd⟩)) = some (toN (Sum.inl ⟨b, hb⟩)) := by
              dsimp only [parentN, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only
              rw [hbd]; dsimp only; rw [dif_pos hb]
            exact Relation.ReflTransGen.tail (ih hx hb) hpar
        exact hgen a.1 u.1 h a.2 u.2
      have hisAncN_newRoot : ∀ w : Fin K', isAncN newRoot w := by
        intro w
        have hgen : ∀ d (v : Fin K'), depthN v = d → isAncN newRoot v := by
          intro d
          induction d with
          | zero =>
            intro v hv
            cases hp : parentN v with
            | none =>
              have hv_eq : v = newRoot := by
                dsimp only [parentN] at hp
                cases hf : fromN v with
                | inr _ => exact eqvN.symm.injective (by simp [fromN, toN, newRoot, hf])
                | inl x =>
                  rw [hf] at hp; dsimp only at hp
                  cases h0 : H0.parent x.1 with
                  | none => rw [h0] at hp; cases hp
                  | some p => rw [h0] at hp; dsimp only at hp; split_ifs at hp <;> cases hp
              subst hv_eq; exact Relation.ReflTransGen.refl
            | some p => have := hdepth_childN v p hp; omega
          | succ d ih =>
            intro v hv
            cases hp : parentN v with
            | none => have := hdepth_rootN v hp; omega
            | some p => exact Relation.ReflTransGen.tail (ih p (by have := hdepth_childN v p hp; omega)) hp
        exact hgen _ w rfl
      -- **Check 1 of Lemma 5.13 (`light_acyclic` at `newRoot` via stored topological ranks)**:
      let rootChildRel : Fin K' → Fin K' → Prop := fun c1 c2 =>
        parentN c1 = some newRoot ∧ parentN c2 = some newRoot ∧ c1 ≠ c2 ∧
        ∃ e : Fin Dp.M, Dp.len e < c ∧ isAncN c1 (leafN (Dp.src e)) ∧ isAncN c2 (leafN (Dp.dst e))
      have hchild_is_maxRet : ∀ ch : Fin K', parentN ch = some newRoot →
          ∃ m : RetNode, ch = toN (Sum.inl m) ∧ isMaxRet m.1 := by
        intro ch hch; dsimp only [parentN] at hch
        cases hf : fromN ch with
        | inr _ => rw [hf] at hch; cases hch
        | inl m =>
          have hcheq : ch = toN (Sum.inl m) := eqvN.symm.injective (by simp [fromN, toN, hf])
          rw [hf] at hch; dsimp only at hch
          cases hp : H0.parent m.1 with
          | none => exact ⟨m, hcheq, m.2, fun _ h => by rw [hp] at h; cases h⟩
          | some p =>
            rw [hp] at hch; dsimp only at hch; split_ifs at hch with hretp
            · have := eqvN.injective (Option.some.inj hch); cases this
            · exact ⟨m, hcheq, m.2, fun p' hp' => by rw [hp] at hp'; cases hp'; exact hretp⟩
      have hrootChildRel_acyc : ∀ c0 : Fin K', ¬ Relation.TransGen rootChildRel c0 c0 := by
        intro c0 hcyc
        have hpath : ∀ a b : Fin K', Relation.TransGen rootChildRel a b →
            ∃ (l : List (Fin K')) (hl : 2 ≤ l.length),
              (∀ i (hi : i + 1 < l.length), rootChildRel (l[i]'(by omega)) (l[i + 1]'hi)) ∧
              l[0]'(by omega) = a ∧ l[l.length - 1]'(by omega) = b := by
          intro a b h
          induction h with
          | @single x hr =>
            refine ⟨[a, x], by simp, fun i hi => ?_, rfl, rfl⟩
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hr
          | @tail x y _ hxy ih =>
            obtain ⟨l, hl2, hsteps, h0, hlast⟩ := ih
            refine ⟨l ++ [y], by simp; omega, fun i hi => ?_, ?_, ?_⟩
            · rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < l.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                exact hsteps i hlt
              · have hieq : i = l.length - 1 := by omega
                subst hieq
                rw [List.getElem_append_left (by omega), hlast]
                have hidx : l.length - 1 + 1 = l.length := by omega
                simp only [hidx, List.getElem_append_right (le_refl l.length), Nat.sub_self, List.getElem_singleton]
                exact hxy
            · rw [List.getElem_append_left (by omega)]; exact h0
            · have hidx : (l ++ [y]).length - 1 = l.length := by simp
              simp only [hidx, List.getElem_append_right (le_refl l.length), Nat.sub_self, List.getElem_singleton]
        obtain ⟨l, hl2, hsteps, h0, hlast⟩ := hpath c0 c0 hcyc
        have hclosed : l[0]'(by omega) = l[l.length - 1]'(by omega) := h0.trans hlast.symm
        have hl_child : ∀ i (hi : i < l.length), parentN (l[i]'hi) = some newRoot := by
          intro i hi
          by_cases hlt : i + 1 < l.length
          · exact (hsteps i hlt).1
          · have hstep0 := hsteps (l.length - 2) (by omega)
            have : l.length - 2 + 1 = i := by omega
            simpa [this] using hstep0.2.1
        let mOf : (i : ℕ) → (i < l.length) → Fin H0.K := fun i hi =>
          (hchild_is_maxRet (l[i]'hi) (hl_child i hi)).choose.1
        have hmOf_eq : ∀ i hi, l[i]'hi = toN (Sum.inl (hchild_is_maxRet (l[i]'hi) (hl_child i hi)).choose) :=
          fun i hi => (hchild_is_maxRet (l[i]'hi) (hl_child i hi)).choose_spec.1
        have hmOf_max : ∀ i hi, isMaxRet (mOf i hi) :=
          fun i hi => (hchild_is_maxRet (l[i]'hi) (hl_child i hi)).choose_spec.2
        have hmOf_closed : mOf 0 (by omega) = mOf (l.length - 1) (by omega) := by
          have h1 := (hmOf_eq 0 (by omega)).symm.trans (hclosed.trans (hmOf_eq (l.length - 1) (by omega)))
          exact congrArg Subtype.val (Sum.inl.inj (eqvN.injective h1))
        have hstep_arc : ∀ i (hi : i + 1 < l.length),
            ∃ e : Fin res.D.M, res.D.len e < c ∧
              ParentAnc H0.parent (mOf i (by omega)) (H0.leaf (res.D.src e)) ∧
              ParentAnc H0.parent (mOf (i + 1) hi) (H0.leaf (res.D.dst e)) := by
          intro i hi
          obtain ⟨_, _, _, e, hlt, ha1, ha2⟩ := hsteps i hi
          rw [hmOf_eq i (by omega)] at ha1
          rw [hmOf_eq (i + 1) hi] at ha2
          exact ⟨e, hlt, hisAncN_to_H0 _ _ ha1, hisAncN_to_H0 _ _ ha2⟩
        by_cases hcross : ∃ (i : ℕ) (hi : i + 1 < l.length),
            parentRoot H0 (mOf i (by omega)) ≠ parentRoot H0 (mOf (i + 1) hi)
        · -- Subcase A: some step crosses original roots → contradicts `H0.root_acyclic`!
          obtain ⟨i0, hi0, hne0⟩ := hcross
          have hstep_rank : ∀ i (hi : i + 1 < l.length),
              H0.rootRank (parentRoot H0 (mOf i (by omega))) ≤
                H0.rootRank (parentRoot H0 (mOf (i + 1) hi)) ∧
              (parentRoot H0 (mOf i (by omega)) ≠ parentRoot H0 (mOf (i + 1) hi) →
                H0.rootRank (parentRoot H0 (mOf i (by omega))) <
                  H0.rootRank (parentRoot H0 (mOf (i + 1) hi))) := by
            intro i hi
            by_cases heq : parentRoot H0 (mOf i (by omega)) = parentRoot H0 (mOf (i + 1) hi)
            · exact ⟨by rw [heq], fun h => absurd heq h⟩
            · obtain ⟨e, _, ha1, ha2⟩ := hstep_arc i hi
              have hr1 : H0.rootOf (H0.leaf (res.D.src e)) = parentRoot H0 (mOf i (by omega)) :=
                (rootOf_eq_parentRoot H0 res.isAnc_root _).trans (parentRoot_eq_of_anc H0 ha1).symm
              have hr2 : H0.rootOf (H0.leaf (res.D.dst e)) = parentRoot H0 (mOf (i + 1) hi) :=
                (rootOf_eq_parentRoot H0 res.isAnc_root _).trans (parentRoot_eq_of_anc H0 ha2).symm
              have hlt := H0.root_acyclic e (by rw [hr1, hr2]; exact heq)
              rw [hr1, hr2] at hlt
              exact ⟨le_of_lt hlt, fun _ => hlt⟩
          exact closed_seq_mono_no_strict hl2
            (fun i hi => H0.rootRank (parentRoot H0 (mOf i hi)))
            (fun i hi => (hstep_rank i hi).1)
            (by rw [hmOf_closed])
            hi0 ((hstep_rank i0 hi0).2 hne0)
        · -- Subcase B: all `mOf i` share ONE `parentRoot H0`, pick deepest common ancestor `C_high`!
          push Not at hcross
          have hsame_root : ∀ i (hi : i < l.length),
              parentRoot H0 (mOf i hi) = parentRoot H0 (mOf 0 (by omega)) := by
            intro i
            induction i with
            | zero => intro _; rfl
            | succ i ih =>
              intro hi
              exact (hcross i hi).symm.trans (ih (by omega))
          let commonAncs : Finset (Fin H0.K) :=
            Finset.univ.filter fun a => ∀ i (hi : i < l.length), ParentAnc H0.parent a (mOf i hi)
          have hca_ne : commonAncs.Nonempty :=
            ⟨parentRoot H0 (mOf 0 (by omega)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
              rw [← hsame_root i hi]; exact parentRoot_anc H0 _⟩⟩
          obtain ⟨C_high, hC_mem, hC_max⟩ := commonAncs.exists_max_image H0.depth hca_ne
          have hC_anc : ∀ i (hi : i < l.length), ParentAnc H0.parent C_high (mOf i hi) :=
            (Finset.mem_filter.mp hC_mem).2
          have hC_ne : ∀ i (hi : i < l.length), C_high ≠ mOf i hi := by
            intro i hi heq
            have h01_ne : mOf 0 (by omega) ≠ mOf 1 (by omega) := by
              intro h
              have := (hsteps 0 (by omega)).2.2.1
              apply this
              rw [hmOf_eq 0 (by omega), hmOf_eq 1 (by omega)]
              congr 2; exact Subtype.ext h
            obtain ⟨j, hj, hji⟩ : ∃ (j : ℕ) (hj : j < l.length), mOf i hi ≠ mOf j hj := by
              by_cases h0i : mOf i hi = mOf 0 (by omega)
              · exact ⟨1, by omega, by rw [h0i]; exact h01_ne⟩
              · exact ⟨0, by omega, h0i⟩
            have hanc_ij : ParentAnc H0.parent (mOf i hi) (mOf j hj) := heq ▸ hC_anc j hj
            generalize ha : mOf i hi = a at hanc_ij hji
            generalize hb : mOf j hj = b at hanc_ij hji
            cases hanc_ij with
            | refl => exact hji rfl
            | @tail p _ hip hpj =>
              subst ha; subst hb
              have hretp : retained p := hret_anc_down _ p hip (hmOf_max i hi).1
              exact (hmOf_max j hj).2 p hpj hretp
          have hC_not_ret : ¬ retained C_high := by
            intro hretC
            have hanc0 := hC_anc 0 (by omega)
            cases hanc0 with
            | refl => exact hC_ne 0 (by omega) rfl
            | @tail p _ hCp hp0 =>
              exact (hmOf_max 0 (by omega)).2 p hp0 (hret_anc_down C_high p hCp hretC)
          have hC_int : H0.isInternal C_high = true := by
            cases hi : H0.isInternal C_high
            · exact absurd (Or.inl hi) hC_not_ret
            · rfl
          have hC_ht : c ≤ H0.height C_high := by
            by_contra hlt; push Not at hlt; exact hC_not_ret (Or.inr hlt)
          let chOf : (i : ℕ) → (hi : i < l.length) → Fin H0.K := fun i hi =>
            (child_of_strict_anc H0 (hC_anc i hi) (hC_ne i hi)).choose
          have hch_spec : ∀ i (hi : i < l.length),
              H0.parent (chOf i hi) = some C_high ∧ ParentAnc H0.parent (chOf i hi) (mOf i hi) :=
            fun i hi => (child_of_strict_anc H0 (hC_anc i hi) (hC_ne i hi)).choose_spec
          have hch_closed : chOf 0 (by omega) = chOf (l.length - 1) (by omega) := by
            have h1 := hch_spec 0 (by omega)
            have h2 := hch_spec (l.length - 1) (by omega)
            have hd1 := H0.depth_child _ _ h1.1
            have hd2 := H0.depth_child _ _ h2.1
            rw [← hmOf_closed] at h2
            exact parentAnc_unique_of_depth H0 h1.2 h2.2 (by omega)
          have hch_diff : ∃ (i : ℕ) (hi : i + 1 < l.length), chOf i (by omega) ≠ chOf (i + 1) hi := by
            by_contra hall
            push Not at hall
            have hsame_ch : ∀ i (hi : i < l.length), chOf i hi = chOf 0 (by omega) := by
              intro i
              induction i with
              | zero => intro _; rfl
              | succ i ih => intro hi; exact (hall i hi).symm.trans (ih (by omega))
            have hmem0 : chOf 0 (by omega) ∈ commonAncs := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun i hi => by rw [← hsame_ch i hi]; exact (hch_spec i hi).2⟩
            have hle := hC_max _ hmem0
            have hdep := H0.depth_child _ _ (hch_spec 0 (by omega)).1
            omega
          obtain ⟨i0, hi0, hne0⟩ := hch_diff
          have hstep_ch : ∀ i (hi : i + 1 < l.length),
              H0.childRank C_high (chOf i (by omega)) ≤ H0.childRank C_high (chOf (i + 1) hi) ∧
              (chOf i (by omega) ≠ chOf (i + 1) hi →
                H0.childRank C_high (chOf i (by omega)) < H0.childRank C_high (chOf (i + 1) hi)) := by
            intro i hi
            by_cases heq : chOf i (by omega) = chOf (i + 1) hi
            · exact ⟨by rw [heq], fun h => absurd heq h⟩
            · obtain ⟨e, hlt_c, ha1, ha2⟩ := hstep_arc i hi
              have hanc1 : H0.isAnc (chOf i (by omega)) (H0.leaf (res.D.src e)) :=
                parentAnc_implies_isAnc H0 (Relation.ReflTransGen.trans (hch_spec i (by omega)).2 ha1)
              have hanc2 : H0.isAnc (chOf (i + 1) hi) (H0.leaf (res.D.dst e)) :=
                parentAnc_implies_isAnc H0 (Relation.ReflTransGen.trans (hch_spec (i + 1) hi).2 ha2)
              have hlt := H0.light_acyclic C_high (chOf i (by omega)) (chOf (i + 1) hi) e
                hC_int (hch_spec i (by omega)).1 (hch_spec (i + 1) hi).1 heq hanc1 hanc2
                (lt_of_lt_of_le hlt_c hC_ht)
              exact ⟨le_of_lt hlt, fun _ => hlt⟩
          exact closed_seq_mono_no_strict hl2
            (fun i hi => H0.childRank C_high (chOf i hi))
            (fun i hi => (hstep_ch i hi).1)
            (by rw [hch_closed])
            hi0 ((hstep_ch i0 hi0).2 hne0)
      -- Stored ranks order the light quotient (replaces the semantic `dagRank`).
      have hidxN_ret : ∀ (a : Fin H0.K) (ha : retained a), idxN a = toN (Sum.inl ⟨a, ha⟩) := by
        intro a ha
        have h' : retF a = true := (hretF a).mpr ha
        show (if h : retF a = true then toN (Sum.inl ⟨a, (hretF a).mp h⟩) else newRoot) = _
        rw [dif_pos h']
      have hparent_maxRet : ∀ m : RetNode, isMaxRet m.1 →
          parentN (toN (Sum.inl m)) = some newRoot := by
        intro m hm
        have hf : fromN (toN (Sum.inl m)) = Sum.inl m := eqvN.symm_apply_apply _
        dsimp only [parentN]; rw [hf]; dsimp only
        cases hp : H0.parent m.1 with
        | none => rfl
        | some p => dsimp only; rw [dif_neg (hm.2 p hp)]
      have hedge_rel : ∀ x y : Fin H0.K, y ∈ graphRun.val.adj x → rootChildRel (idxN x) (idxN y) := by
        intro x y hxy
        have hmem : (x, y) ∈ arcsRun.val := by
          change y ∈ (buildDirectedAdjacency Prod.fst Prod.snd arcsRun.val).val x at hxy
          obtain ⟨q, hq, hqx, hqy⟩ := (buildDirectedAdjacency_mem _ _ _ x y).mp hxy
          rw [← hqx, ← hqy]; exact hq
        obtain ⟨e, _, ⟨hlt, hne⟩, hx, hy⟩ :=
          (collectRootChildArcs_mem H0 c maxRetAnc id _ x y).mp hmem
        obtain ⟨hsm, hsa⟩ := hmaxRetAnc_spec (H0.leaf (res.D.src e)) (hleaf_ret _)
        obtain ⟨hdm, hda⟩ := hmaxRetAnc_spec (H0.leaf (res.D.dst e)) (hleaf_ret _)
        change maxRetAnc (H0.leaf (res.D.src e)) = x at hx
        change maxRetAnc (H0.leaf (res.D.dst e)) = y at hy
        subst hx; subst hy
        rw [hidxN_ret _ hsm.1, hidxN_ret _ hdm.1]
        refine ⟨hparent_maxRet ⟨_, hsm.1⟩ hsm, hparent_maxRet ⟨_, hdm.1⟩ hdm, ?_, e, hlt, ?_, ?_⟩
        · intro h
          exact hne (congrArg Subtype.val (Sum.inl.inj (eqvN.injective h)))
        · exact hH0_to_isAncN ⟨_, hsm.1⟩ ⟨_, hleaf_ret _⟩ hsa
        · exact hH0_to_isAncN ⟨_, hdm.1⟩ ⟨_, hleaf_ret _⟩ hda
      have hgraph_dag : graphRun.val.IsDAG := by
        refine digraph_isDAG_of_rel graphRun.val (fun a b => rootChildRel (idxN a) (idxN b))
          hedge_rel ?_
        intro a h
        exact hrootChildRel_acyc (idxN a) (Relation.TransGen.lift idxN (fun _ _ h' => h') a a h)
      have hrankN_inl : ∀ m : RetNode, rankN (toN (Sum.inl m)) = rankRun.val m.1 := by
        intro m
        have hf : fromN (toN (Sum.inl m)) = Sum.inl m := eqvN.symm_apply_apply _
        dsimp only [rankN]; rw [hf]
      have hrank_lt : ∀ c1 c2 : Fin K', rootChildRel c1 c2 → rankN c1 < rankN c2 := by
        intro c1 c2 hrel
        obtain ⟨hc1, hc2, hne, e, hlt, ha1, ha2⟩ := hrel
        obtain ⟨m1, hm1eq, hm1⟩ := hchild_is_maxRet c1 hc1
        obtain ⟨m2, hm2eq, hm2⟩ := hchild_is_maxRet c2 hc2
        have hs : maxRetAnc (H0.leaf (res.D.src e)) = m1.1 := by
          apply hmaxRetAnc_eq_of_anc hm1
          rw [hm1eq] at ha1
          exact hisAncN_to_H0 m1 ⟨_, hleaf_ret _⟩ ha1
        have hd : maxRetAnc (H0.leaf (res.D.dst e)) = m2.1 := by
          apply hmaxRetAnc_eq_of_anc hm2
          rw [hm2eq] at ha2
          exact hisAncN_to_H0 m2 ⟨_, hleaf_ret _⟩ ha2
        have hmem : (m1.1, m2.1) ∈ arcsRun.val := by
          refine (collectRootChildArcs_mem H0 c maxRetAnc id _ m1.1 m2.1).mpr
            ⟨e, List.mem_finRange e, ⟨hlt, ?_⟩, hs, hd⟩
          rw [hs, hd]; intro h; apply hne; rw [hm1eq, hm2eq]
          congr 2; exact Subtype.ext h
        have hadj : m2.1 ∈ graphRun.val.adj m1.1 := by
          change m2.1 ∈ (buildDirectedAdjacency Prod.fst Prod.snd arcsRun.val).val m1.1
          exact (buildDirectedAdjacency_mem _ _ _ m1.1 m2.1).mpr ⟨(m1.1, m2.1), hmem, rfl, rfl⟩
        rw [hm1eq, hm2eq, hrankN_inl, hrankN_inl]
        exact buildTopoRanksOpt_lt graphRun.val hgraph_dag m1.1 m2.1 hadj
      let childRankN : Fin K' → Fin K' → ℕ := fun C ch =>
        match fromN C with
        | Sum.inr () => rankN ch
        | Sum.inl y =>
          match fromN ch with
          | Sum.inr () => 0
          | Sum.inl c0 => H0.childRank y.1 c0.1
      let allLinks : List (PhysLink Dp) := addedLinks ++ liftedOldLinks
      let H_cap : OrderedHierarchy Dp :=
        { K := K'
          parent := parentN
          depth := depthN
          depth_root := hdepth_rootN
          depth_child := hdepth_childN
          leaf := leafN
          leaf_inj := hleaf_injN
          leaf_is_leaf := hleaf_is_leafN
          isInternal := isIntN
          isInternal_iff := hisInt_iffN
          internal_deg_ge_two := hdeg2N
          height := heightN
          height_pos := hheight_posN
          height_mono := hheight_monoN
          c0 := 2
          c0_ge_one := by norm_num
          links := allLinks
          rootRank := fun _ => 0
          childRank := childRankN
          isAnc := isAncN
          isAnc_refl := hisAnc_reflN
          isAnc_parent := hisAnc_parentN
          rootOf := fun _ => newRoot
          rootOf_isRoot := fun _ => hparent_newRoot
          rootOf_anc := hisAncN_newRoot
          root_acyclic := fun _ hne => absurd rfl hne
          light_acyclic := fun C c1 c2 e hInt hc1 hc2 hne ha1 ha2 hlt => by
            cases hC : fromN C with
            | inr _ =>
              have hCeq : C = newRoot := eqvN.symm.injective (by simp [fromN, toN, newRoot, hC])
              subst hCeq
              have hht : heightN newRoot = c := by simp [heightN, newRoot, fromN, toN]
              rw [hht] at hlt
              have hrel : rootChildRel c1 c2 := ⟨hc1, hc2, hne, e, hlt, ha1, ha2⟩
              have hcr := hrank_lt c1 c2 hrel
              simpa [childRankN, newRoot, fromN, toN] using hcr
            | inl y =>
              have hy_int : H0.isInternal y.1 = true := by simpa [isIntN, hC] using hInt
              have hCeq : C = toN (Sum.inl y) := eqvN.symm.injective (by simp [fromN, toN, hC])
              have hch_H0 : ∀ ch : Fin K', parentN ch = some C →
                  ∃ u : RetNode, ch = toN (Sum.inl u) ∧ H0.parent u.1 = some y.1 := by
                intro ch hch; dsimp only [parentN] at hch
                cases hf : fromN ch with
                | inr _ => rw [hf] at hch; cases hch
                | inl u =>
                  have hcheq : ch = toN (Sum.inl u) := eqvN.symm.injective (by simp [fromN, toN, hf])
                  rw [hf] at hch; dsimp only at hch
                  cases hp : H0.parent u.1 with
                  | none =>
                    rw [hp] at hch; dsimp only at hch
                    have := eqvN.injective ((Option.some.inj hch).trans hCeq); cases this
                  | some p =>
                    rw [hp] at hch; dsimp only at hch; split_ifs at hch with hretp
                    · have h1 := eqvN.injective ((Option.some.inj hch).trans hCeq)
                      cases h1; exact ⟨u, hcheq, hp⟩
                    · have := eqvN.injective ((Option.some.inj hch).trans hCeq); cases this
              obtain ⟨u1, hu1_eq, hu1_p⟩ := hch_H0 c1 hc1
              obtain ⟨u2, hu2_eq, hu2_p⟩ := hch_H0 c2 hc2
              have hu12_ne : u1.1 ≠ u2.1 := fun he => hne (by rw [hu1_eq, hu2_eq]; congr 2; exact Subtype.ext he)
              have ha1' : H0.isAnc u1.1 (H0.leaf (res.D.src e)) :=
                parentAnc_implies_isAnc H0 (hisAncN_to_H0 u1 _ (hu1_eq ▸ ha1))
              have ha2' : H0.isAnc u2.1 (H0.leaf (res.D.dst e)) :=
                parentAnc_implies_isAnc H0 (hisAncN_to_H0 u2 _ (hu2_eq ▸ ha2))
              have hht : heightN C = H0.height y.1 := by simp [heightN, hC]
              rw [hht] at hlt
              have hcr := H0.light_acyclic y.1 u1.1 u2.1 e hy_int hu1_p hu2_p hu12_ne ha1' ha2' hlt
              simpa [childRankN, hC, hu1_eq, hu2_eq, fromN, toN] using hcr
          children_connected := fun C hInt c1 c2 hc1 hc2 => by
            cases hC : fromN C with
            | inr _ =>
              have hCeq : C = newRoot := eqvN.symm.injective (by simp [fromN, toN, newRoot, hC])
              subst hCeq
              let chOfState : Fin Dp.N → Fin K' := fun x =>
                toN (Sum.inl ⟨maxRetAnc (H0.leaf x), (hmaxRetAnc_spec (H0.leaf x) (hleaf_ret x)).1.1⟩)
              have hch_par : ∀ x : Fin Dp.N, parentN (chOfState x) = some newRoot := by
                intro x; dsimp only [parentN, chOfState, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only
                have hm := (hmaxRetAnc_spec (H0.leaf x) (hleaf_ret x)).1
                cases hp : H0.parent (maxRetAnc (H0.leaf x)) with
                | none => rfl
                | some p => simp [hm.2 p hp]
              have hch_anc : ∀ x : Fin Dp.N, isAncN (chOfState x) (leafN x) := fun x =>
                hH0_to_isAncN _ _ (hmaxRetAnc_spec (H0.leaf x) (hleaf_ret x)).2
              let ConnRel : Fin K' → Fin K' → Prop := fun a b =>
                parentN a = some newRoot ∧ parentN b = some newRoot ∧
                ∃ lk ∈ allLinks, lk.weight ≤ 2 * heightN newRoot ∧
                  ((isAncN a (leafN lk.x) ∧ isAncN b (leafN lk.y)) ∨
                   (isAncN b (leafN lk.x) ∧ isAncN a (leafN lk.y)))
              have hstep_link : ∀ lk ∈ addedLinks,
                  Relation.ReflTransGen ConnRel (chOfState lk.x) (chOfState lk.y) ∧
                  Relation.ReflTransGen ConnRel (chOfState lk.y) (chOfState lk.x) := by
                intro lk hlk
                have hw : lk.weight ≤ 2 * heightN newRoot := by
                  have h1 := le_of_lt (hadded_lt lk hlk)
                  simpa [heightN, newRoot, fromN, toN] using h1
                have hmem : lk ∈ allLinks := List.mem_append_left _ hlk
                exact ⟨Relation.ReflTransGen.single
                    ⟨hch_par lk.x, hch_par lk.y, lk, hmem, hw, Or.inl ⟨hch_anc lk.x, hch_anc lk.y⟩⟩,
                  Relation.ReflTransGen.single
                    ⟨hch_par lk.y, hch_par lk.x, lk, hmem, hw, Or.inr ⟨hch_anc lk.x, hch_anc lk.y⟩⟩⟩
              have htree_conn : ∀ {u v : Fin atom.graph.n} (w : atom.graph.toMultigraph.Walk u v),
                  WalkUsesOnly atom.spanTree.edges w →
                  Relation.ReflTransGen ConnRel
                    (chOfState (res.nativeEntry u)) (chOfState (res.nativeEntry v)) := by
                intro u v w hw
                induction w with
                | nil _ => exact Relation.ReflTransGen.refl
                | @cons a b d e hstep rest ih =>
                  let lk : PhysLink Dp :=
                    { x := res.nativeEntry (atom.graph.u e)
                      y := res.nativeEntry (atom.graph.v e)
                      weight := atom.graph.w e
                      weight_nonneg := atom.graph.w_nonneg e
                      certified := by
                        change phys.dist (atom.proj (res.D.proj (res.nativeEntry _)))
                          (atom.proj (res.D.proj (res.nativeEntry _))) ≤ _
                        rw [res.nativeEntry_proj, res.nativeEntry_proj]
                        exact atom.edge_feasible e }
                  have hlk : lk ∈ addedLinks :=
                    List.mem_append_right _ (htree_mem e hw.1)
                  have h12 := hstep_link lk hlk
                  rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Relation.ReflTransGen.trans h12.1 (ih hw.2)
                  · exact Relation.ReflTransGen.trans h12.2 (ih hw.2)
              obtain ⟨m1, hm1_eq, hm1_max⟩ := hchild_is_maxRet c1 hc1
              obtain ⟨m2, hm2_eq, hm2_max⟩ := hchild_is_maxRet c2 hc2
              obtain ⟨x1, hx1⟩ := exists_leaf_desc H0 m1.1
              obtain ⟨x2, hx2⟩ := exists_leaf_desc H0 m2.1
              have hch1 : chOfState x1 = c1 := by
                rw [hm1_eq]; dsimp only [chOfState]; congr 2; exact Subtype.ext (hmaxRetAnc_eq_of_anc hm1_max hx1)
              have hch2 : chOfState x2 = c2 := by
                rw [hm2_eq]; dsimp only [chOfState]; congr 2; exact Subtype.ext (hmaxRetAnc_eq_of_anc hm2_max hx2)
              have hz1 : Relation.ReflTransGen ConnRel (chOfState x1) (chOfState (res.nativeEntry (res.D.proj x1))) := by
                let lk1 : PhysLink Dp :=
                  { x := x1
                    y := res.nativeEntry (res.D.proj x1)
                    weight := 0
                    weight_nonneg := le_refl 0
                    certified := by
                      change phys.dist (atom.proj (res.D.proj x1))
                        (atom.proj (res.D.proj (res.nativeEntry (res.D.proj x1)))) ≤ _
                      rw [res.nativeEntry_proj, phys.dist_self] }
                exact (hstep_link lk1 (List.mem_append_left _ (hzero_mem x1))).1
              have hz2 : Relation.ReflTransGen ConnRel (chOfState (res.nativeEntry (res.D.proj x2))) (chOfState x2) := by
                let lk2 : PhysLink Dp :=
                  { x := x2
                    y := res.nativeEntry (res.D.proj x2)
                    weight := 0
                    weight_nonneg := le_refl 0
                    certified := by
                      change phys.dist (atom.proj (res.D.proj x2))
                        (atom.proj (res.D.proj (res.nativeEntry (res.D.proj x2)))) ≤ _
                      rw [res.nativeEntry_proj, phys.dist_self] }
                exact (hstep_link lk2 (List.mem_append_left _ (hzero_mem x2))).2
              have hmid := htree_conn (treePath atom.spanTree (res.D.proj x1) (res.D.proj x2))
                (treePath_usesOnly atom.spanTree _ _)
              rw [← hch1, ← hch2]
              exact Relation.ReflTransGen.trans hz1 (Relation.ReflTransGen.trans hmid hz2)
            | inl y =>
              have hy_int : H0.isInternal y.1 = true := by simpa [isIntN, hC] using hInt
              have hCeq : C = toN (Sum.inl y) := eqvN.symm.injective (by simp [fromN, toN, hC])
              have hch_H0 : ∀ ch : Fin K', parentN ch = some C →
                  ∃ u : RetNode, ch = toN (Sum.inl u) ∧ H0.parent u.1 = some y.1 := by
                intro ch hch; dsimp only [parentN] at hch
                cases hf : fromN ch with
                | inr _ => rw [hf] at hch; cases hch
                | inl u =>
                  have hcheq : ch = toN (Sum.inl u) := eqvN.symm.injective (by simp [fromN, toN, hf])
                  rw [hf] at hch; dsimp only at hch
                  cases hp : H0.parent u.1 with
                  | none =>
                    rw [hp] at hch; dsimp only at hch
                    have := eqvN.injective ((Option.some.inj hch).trans hCeq); cases this
                  | some p =>
                    rw [hp] at hch; dsimp only at hch; split_ifs at hch with hretp
                    · have h1 := eqvN.injective ((Option.some.inj hch).trans hCeq)
                      cases h1; exact ⟨u, hcheq, hp⟩
                    · have := eqvN.injective ((Option.some.inj hch).trans hCeq); cases this
              obtain ⟨u1, hu1_eq, hu1_p⟩ := hch_H0 c1 hc1
              obtain ⟨u2, hu2_eq, hu2_p⟩ := hch_H0 c2 hc2
              have hconn0 := H0.children_connected y.1 hy_int u1.1 u2.1 hu1_p hu2_p
              have hht : heightN C = H0.height y.1 := by simp [heightN, hC]
              have hgen : ∀ a b : Fin H0.K,
                  Relation.ReflTransGen
                    (fun a b : Fin H0.K =>
                      H0.parent a = some y.1 ∧ H0.parent b = some y.1 ∧
                      ∃ lk ∈ H0.links, lk.weight ≤ H0.c0 * H0.height y.1 ∧
                        ((H0.isAnc a (H0.leaf lk.x) ∧ H0.isAnc b (H0.leaf lk.y)) ∨
                         (H0.isAnc b (H0.leaf lk.x) ∧ H0.isAnc a (H0.leaf lk.y)))) a b →
                  ∀ (ha : retained a) (hb : retained b),
                  Relation.ReflTransGen
                    (fun a' b' : Fin K' =>
                      parentN a' = some C ∧ parentN b' = some C ∧
                      ∃ lk ∈ allLinks, lk.weight ≤ 2 * heightN C ∧
                        ((isAncN a' (leafN lk.x) ∧ isAncN b' (leafN lk.y)) ∨
                         (isAncN b' (leafN lk.x) ∧ isAncN a' (leafN lk.y))))
                    (toN (Sum.inl ⟨a, ha⟩)) (toN (Sum.inl ⟨b, hb⟩)) := by
                intro a b h
                induction h with
                | refl => intro _ _; exact Relation.ReflTransGen.refl
                | @tail d e _ hde ih =>
                  intro ha he
                  obtain ⟨hd_p, he_p, lk, hlk_mem, hlk_w, hor⟩ := hde
                  have hd : retained d := hret_down d y.1 hd_p y.2
                  refine Relation.ReflTransGen.tail (ih ha hd) ⟨?_, ?_, liftAtomPhysLink atom res lk,
                    List.mem_append_right _ (List.mem_map.mpr ⟨lk, hlk_mem, rfl⟩), ?_, ?_⟩
                  · dsimp only [parentN, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hd_p]; dsimp only; rw [dif_pos y.2, hCeq]
                  · dsimp only [parentN, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only; rw [he_p]; dsimp only; rw [dif_pos y.2, hCeq]
                  · rw [hht, ← res.c0_eq]; exact hlk_w
                  · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · left
                      exact ⟨hH0_to_isAncN ⟨d, hd⟩ _ ((isAnc_iff_parentAnc H0 res.isAnc_root _ _).mp h1),
                        hH0_to_isAncN ⟨e, he⟩ _ ((isAnc_iff_parentAnc H0 res.isAnc_root _ _).mp h2)⟩
                    · right
                      exact ⟨hH0_to_isAncN ⟨e, he⟩ _ ((isAnc_iff_parentAnc H0 res.isAnc_root _ _).mp h1),
                        hH0_to_isAncN ⟨d, hd⟩ _ ((isAnc_iff_parentAnc H0 res.isAnc_root _ _).mp h2)⟩
              rw [hu1_eq, hu2_eq]
              exact hgen u1.1 u2.1 hconn0 u1.2 u2.2 }
      exact ⟨⟨H_cap, newRoot⟩, rfl, hisAnc_rootN, hparent_newRoot, fun _ => rfl, hheight_le_cN,
        fun lk hlk => List.mem_append_left _ hlk⟩
    · -- Case 1: `maxRetSet.card ≤ 1` → every node of `H0` is retained and `H0` has a single root!
      have h2 : ¬ 2 ≤ maxRetSet.card := hcnt ▸ h2'
      have hall_ret : ∀ u : Fin H0.K, retained u := by
        by_contra hnot
        push Not at hnot
        let bad := Finset.univ.filter fun u : Fin H0.K => ¬ retained u
        obtain ⟨u0, hu0⟩ := hnot
        have hbad_ne : bad.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
        obtain ⟨u, hu_mem, hu_max⟩ := bad.exists_max_image H0.depth hbad_ne
        have hu_nret : ¬ retained u := (Finset.mem_filter.mp hu_mem).2
        have hu_int : H0.isInternal u = true := by
          cases hi : H0.isInternal u
          · exact absurd (Or.inl hi) hu_nret
          · rfl
        have hdeg := H0.internal_deg_ge_two u hu_int
        obtain ⟨c1, hc1, c2, hc2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun c : Fin H0.K => H0.parent c = some u).card)
        have hpc1 : H0.parent c1 = some u := (Finset.mem_filter.mp hc1).2
        have hpc2 : H0.parent c2 = some u := (Finset.mem_filter.mp hc2).2
        have hret1 : retained c1 := by
          by_contra h1
          have hle := hu_max c1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          have := H0.depth_child c1 u hpc1; omega
        have hret2 : retained c2 := by
          by_contra h2
          have hle := hu_max c2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          have := H0.depth_child c2 u hpc2; omega
        have hm1 : c1 ∈ maxRetSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hret1, fun p hp => by rw [hpc1] at hp; cases hp; exact hu_nret⟩
        have hm2 : c2 ∈ maxRetSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hret2, fun p hp => by rw [hpc2] at hp; cases hp; exact hu_nret⟩
        have := Finset.one_lt_card.mpr ⟨c1, hm1, c2, hm2, hne⟩
        omega
      have hroot_some : rootRun.val.isSome :=
        findRootTraced_isSome H0 _ (H0.rootOf (H0.leaf (res.nativeEntry ⟨0, atom.graph.n_pos⟩)))
          (List.mem_finRange _) (H0.rootOf_isRoot _)
      let r0 := rootRun.val.get hroot_some
      have hr0_root : H0.parent r0 = none :=
        findRootTraced_spec H0 _ r0 (Option.some_get hroot_some).symm
      have hr0_mem : r0 ∈ maxRetSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_ret r0, fun _ h => by rw [hr0_root] at h; cases h⟩
      have hr0_unique : ∀ m ∈ maxRetSet, m = r0 := fun m hm => by
        by_contra hne
        have := Finset.one_lt_card.mpr ⟨m, hm, r0, hr0_mem, hne⟩; omega
      have hroot_eq : ∀ r : Fin H0.K, H0.parent r = none → r = r0 := fun r hr =>
        hr0_unique r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_ret r, fun _ h => by rw [hr] at h; cases h⟩)
      have hr0_isRoot : H0.parent r0 = none := by
        cases hp : H0.parent r0 with
        | none => rfl
        | some p => exact absurd (hall_ret p) ((Finset.mem_filter.mp hr0_mem).2.2 p hp)
      let allLinks : List (PhysLink Dp) := addedLinks ++ liftedOldLinks
      let H_lift : OrderedHierarchy Dp :=
        { K := H0.K
          parent := H0.parent
          depth := H0.depth
          depth_root := H0.depth_root
          depth_child := H0.depth_child
          leaf := H0.leaf
          leaf_inj := H0.leaf_inj
          leaf_is_leaf := H0.leaf_is_leaf
          isInternal := H0.isInternal
          isInternal_iff := H0.isInternal_iff
          internal_deg_ge_two := H0.internal_deg_ge_two
          height := H0.height
          height_pos := H0.height_pos
          height_mono := H0.height_mono
          c0 := H0.c0
          c0_ge_one := H0.c0_ge_one
          links := allLinks
          rootRank := H0.rootRank
          childRank := H0.childRank
          isAnc := H0.isAnc
          isAnc_refl := H0.isAnc_refl
          isAnc_parent := H0.isAnc_parent
          rootOf := H0.rootOf
          rootOf_isRoot := H0.rootOf_isRoot
          rootOf_anc := H0.rootOf_anc
          root_acyclic := H0.root_acyclic
          light_acyclic := H0.light_acyclic
          children_connected := fun C hInt c1 c2 hc1 hc2 => by
            have hconn := H0.children_connected C hInt c1 c2 hc1 hc2
            clear hc1 hc2
            induction hconn with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b _ hab ih =>
              obtain ⟨ha, hb, lk, hlk, hw, hor⟩ := hab
              exact Relation.ReflTransGen.tail ih
                ⟨ha, hb, liftAtomPhysLink atom res lk,
                 List.mem_append_right _ (List.mem_map.mpr ⟨lk, hlk, rfl⟩), hw, hor⟩ }
      refine ⟨⟨H_lift, r0⟩, res.c0_eq, res.isAnc_root, hr0_isRoot,
        fun u => hroot_eq (H0.rootOf u) (H0.rootOf_isRoot u), fun u hu => ?_,
        fun lk hlk => List.mem_append_left _ hlk⟩
      rcases hall_ret u with hf | hlt
      · change H0.isInternal u = true at hu; rw [hu] at hf; cases hf
      · exact le_of_lt hlt
  exact
    { val :=
      { D := Dp
        N_le := res.N_le
        copies_per_vertex_le := res.copies_per_vertex_le
        M_le := res.M_le
        H := cappedData.1.1
        c0_eq := cappedData.2.1
        isAnc_root := cappedData.2.2.1
        singleRoot := cappedData.1.2
        singleRoot_isRoot := cappedData.2.2.2.1
        all_rootOf_eq := cappedData.2.2.2.2.1
        height_le_c := cappedData.2.2.2.2.2.1
        newRootLinks := addedLinks
        newRootLinks_lt := hadded_lt
        newRootLinks_mem := cappedData.2.2.2.2.2.2
        localProj := res.D.proj
        proj_eq := fun _ => rfl
        nativeEntry := res.nativeEntry
        nativeEntry_localProj := res.nativeEntry_proj
        geodesic_realized := fun s t p hgeo => by
          obtain ⟨x, hxt, q, hqlen⟩ := res.geodesic_realized s t p hgeo
          exact ⟨x, hxt, liftAtomWalk atom res q, (liftAtomWalk_len atom res q).trans hqlen⟩
        walk_local_dist_le := fun q => by
          have h1 := (unliftAtomWalk atom res q).phys_dist_le
          rw [unliftAtomWalk_len atom res q] at h1
          exact h1 }
      trace := flagsRun.trace ++ marrRun.trace ++ retListRun.trace ++ packRun.trace ++
        arcsRun.trace ++ graphRun.trace ++ rankRun.trace ++ cntRun.trace ++ rootRun.trace ++
        zeroRun.trace ++ treeEdgesRun.trace ++ treeRun.trace }

theorem capLocalHierarchy_cost_le {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (res : LocalHierarchyResult atom.graph) :
    ((capLocalHierarchy atom res).cost : ℝ) ≤ 160 * (atom.graph.m : ℝ) + 500 * (atom.graph.n : ℝ) := by
  have key : (capLocalHierarchy atom res).cost ≤ 160 * atom.graph.m + 500 * atom.graph.n := by
    unfold capLocalHierarchy
    dsimp only
    simp only [Comp.cost, List.length_append]
    have hK : res.H.K ≤ 2 * res.D.N := res.H.K_le_two_mul_N
    have hN := res.N_le
    have hM := res.M_le
    have hn := atom.graph.n_pos
    refine le_trans (b := 3 * res.H.K + (25 * res.H.K + 1) + 2 * res.H.K + 6 * res.H.K + 7 * res.D.M +
        (res.H.K + 4 * res.D.M) + (12 * res.H.K + 8 * res.D.M + 1) + 4 * res.H.K + res.H.K +
        res.D.N + 2 * atom.graph.m + atom.graph.m) ?_ ?_
    · gcongr
      · exact buildRetainedFlags_cost _ _
      · exact buildMaxRetAnc_cost _ _
      · exact filterTraced_finRange_cost _
      · exact packVertices_filter_cost _ _
      · exact collectRootChildArcs_finRange_cost _ _ _ _
      · exact rootChildGraph_cost _ _ _
      · exact rootChildRanks_cost _ _ _
      · exact countMaxRetained_finRange_cost _ _
      · exact findRootTraced_finRange_cost _
      · exact mapTraced_finRange_cost _
      · exact filterTraced_finRange_cost _
      · exact (mapTraced_filter_cost _ _ _).trans (by simp)
    · omega
  exact_mod_cast key

/-- `capLocalHierarchy atom res` appends one zero link per state and one link per tree edge to
`res.H.links`. -/
theorem capLocalHierarchy_links_length_bound {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (res : LocalHierarchyResult atom.graph) :
    (capLocalHierarchy atom res).val.H.links.length ≤
      res.D.N + atom.graph.n + res.H.links.length := by
  classical
  have htree : ((List.finRange atom.graph.m).filter
      (fun e => decide (e ∈ atom.spanTree.edges))).length ≤ atom.graph.n := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    have hs : ((List.finRange atom.graph.m).filter
        (fun e => decide (e ∈ atom.spanTree.edges))).toFinset = atom.spanTree.edges := by
      ext e; simp
    rw [hs]
    have h1 := atom.spanTree.card_edges atom.graph.n_pos
    omega
  unfold capLocalHierarchy
  dsimp only
  split_ifs <;>
  · simp only [List.length_append, List.length_map, mapTraced_val, filterTraced_val,
      List.length_finRange]
    change res.D.N + _ + res.H.links.length ≤ _
    have := htree
    convert Nat.add_le_add_right (Nat.add_le_add_left this res.D.N) res.H.links.length using 3

end CapLocalHierarchy

end SSSP.Local
