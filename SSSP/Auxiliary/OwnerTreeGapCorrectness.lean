import SSSP.Auxiliary.OwnerSignedGaps
import SSSP.Auxiliary.FamilySchedule

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local

def rootedTreeAsForest {n : ℕ} (tree : RootedTree n) : RootedForest n :=
  ⟨tree.parent, tree.depth, tree.depth_root, tree.depth_parent⟩

theorem rootedTreeAsForest_up {n : ℕ} (tree : RootedTree n) (v : Fin n) (steps : ℕ) :
    (rootedTreeAsForest tree).ancestorUp v steps = tree.ancestorUp v steps := by
  induction steps generalizing v with
  | zero => rfl
  | succ steps ih =>
      cases hp : tree.parent v with
      | none => simp [RootedForest.ancestorUp, RootedTree.ancestorUp, rootedTreeAsForest, hp]
      | some p =>
          simpa only [RootedForest.ancestorUp, RootedTree.ancestorUp, rootedTreeAsForest, hp] using ih p

theorem rootedTreeAsForest_ancestor {n : ℕ} (tree : RootedTree n) (a v : Fin n) :
    (rootedTreeAsForest tree).IsAncestor a v ↔ tree.IsAncestor a v := by
  unfold RootedForest.IsAncestor RootedTree.IsAncestor RootedForest.ancestorAt RootedTree.ancestorAt
  simp only [rootedTreeAsForest_up]
  rfl

theorem treeRootPath_ancestor {G : Multigraph} (tree : SpanningTree G) (root v a : Fin G.n)
    (ha : a ∈ (treePath tree v root).support) :
    (rootedOfTree tree root).IsAncestor a v := by
  have aux : ∀ d (v : Fin G.n), (rootedOfTree tree root).depth v = d →
      ∀ a ∈ (treePath tree v root).support, (rootedOfTree tree root).IsAncestor a v := by
    intro d
    induction d with
    | zero =>
        intro v hv a ha
        cases hp : treeParent tree root v with
        | none =>
            have he := (treeParent_eq_none_iff tree root v).mp hp
            subst v
            rw [treePath_self] at ha
            simp only [Multigraph.Walk.support, List.mem_singleton] at ha
            subst a
            exact (rootedOfTree tree root).isAncestor_refl _
        | some p =>
            have h := (rootedOfTree tree root).depth_parent v p hp
            omega
    | succ d ih =>
        intro v hv a ha
        cases hp : treeParent tree root v with
        | none =>
            have h := (rootedOfTree tree root).depth_root v hp
            omega
        | some p =>
            obtain ⟨e, he, step, hedge, hdepth, hpath⟩ := treeParent_some_spec tree root v p hp
            have hd : (rootedOfTree tree root).depth p = d := by
              have h := (rootedOfTree tree root).depth_parent v p hp
              omega
            rw [hpath] at ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact (rootedOfTree tree root).isAncestor_refl _
            · exact (rootedOfTree tree root).isAncestor_trans (ih p hd a ha)
                ((rootedOfTree tree root).isAncestor_parent hp)
  exact aux _ v rfl a ha

theorem simpleTreeWalk_intersection {G : Multigraph} :
    ∀ {u v w : Fin G.n} (left : G.Walk u v) (right : G.Walk v w),
      (left.append right).support.Nodup →
      ∀ z, z ∈ left.support → z ∈ right.support → z = v := by
  intro u v w left
  induction left with
  | nil v =>
      intro right hn z hz _
      simpa only [Multigraph.Walk.support, List.mem_singleton] using hz
  | @cons u x v e step rest ih =>
      intro right hn z hz hr
      have hnd := List.nodup_cons.mp hn
      rcases List.mem_cons.mp hz with hz | hz
      · subst z
        exact False.elim (hnd.1 ((walk_support_append_mem rest right u).mpr (Or.inr hr)))
      · exact ih right hnd.2 z hz hr

theorem rootedForest_lca_on_treePath {G : Multigraph} (tree : SpanningTree G)
    (root u v c : Fin G.n)
    (hc : (rootedTreeAsForest (rootedOfTree tree root)).lca u v = some c) :
    c ∈ (treePath tree u v).support := by
  let forest := rootedTreeAsForest (rootedOfTree tree root)
  have hcommon := forest.lca_is_common_ancestor hc
  obtain ⟨median, hmuv, hmvr, hmru⟩ := treePath_median tree u v root
  have hmu : forest.IsAncestor median u := by
    apply (rootedTreeAsForest_ancestor _ _ _).mpr
    apply treeRootPath_ancestor tree root u median
    rw [← treePath_reverse tree root u, walk_support_reverse_mem]
    exact hmru
  have hmv : forest.IsAncestor median v :=
    (rootedTreeAsForest_ancestor _ _ _).mpr (treeRootPath_ancestor tree root v median hmvr)
  have hdepth := forest.lca_greatest_depth hc median hmu hmv
  have hmc : forest.IsAncestor median c := by
    refine ⟨hdepth, ?_⟩
    rw [← hcommon.1.2, forest.ancestorAt_ancestorAt hdepth hcommon.1.1]
    exact hmu.2
  have hcu : (rootedOfTree tree root).IsAncestor c u :=
    (rootedTreeAsForest_ancestor _ _ _).mp hcommon.1
  have hcv : (rootedOfTree tree root).IsAncestor c v :=
    (rootedTreeAsForest_ancestor _ _ _).mp hcommon.2
  have hmcu : c ∈ (treePath tree median u).support :=
    rootedOfTree_mem_treePath_of_isAncestor tree root median u
      ((rootedTreeAsForest_ancestor _ _ _).mp hmu) c
      ((rootedTreeAsForest_ancestor _ _ _).mp hmc) hcu
  have hmcv : c ∈ (treePath tree median v).support :=
    rootedOfTree_mem_treePath_of_isAncestor tree root median v
      ((rootedTreeAsForest_ancestor _ _ _).mp hmv) c
      ((rootedTreeAsForest_ancestor _ _ _).mp hmc) hcv
  have hc_eq : c = median := by
    apply simpleTreeWalk_intersection (treePath tree u median) (treePath tree median v)
      ((treePath_split tree hmuv).symm ▸ treePath_nodup tree u v) c
    · rw [← treePath_reverse tree median u, walk_support_reverse_mem]
      exact hmcu
    · exact hmcv
  exact hc_eq.symm ▸ hmuv

theorem rootedTreeDistance_lca_formula {G : Multigraph} (tree : SpanningTree G)
    (root u v c : Fin G.n)
    (hc : (rootedTreeAsForest (rootedOfTree tree root)).lca u v = some c) :
    D_T tree root u + D_T tree root v - 2 * D_T tree root c = D_T tree u v := by
  have hcommon := (rootedTreeAsForest (rootedOfTree tree root)).lca_is_common_ancestor hc
  have hroot : ∀ x, (rootedOfTree tree root).IsAncestor root x :=
    rootedOfTree_isAncestor_root tree root
  have hcu : c ∈ (treePath tree root u).support :=
    rootedOfTree_mem_treePath_of_isAncestor tree root root u (hroot u) c (hroot c)
      ((rootedTreeAsForest_ancestor _ _ _).mp hcommon.1)
  have hcv : c ∈ (treePath tree root v).support :=
    rootedOfTree_mem_treePath_of_isAncestor tree root root v (hroot v) c (hroot c)
      ((rootedTreeAsForest_ancestor _ _ _).mp hcommon.2)
  have hu := D_T_eq_add_of_mem_treePath tree hcu
  have hv := D_T_eq_add_of_mem_treePath tree hcv
  have huv := D_T_eq_add_of_mem_treePath tree (rootedForest_lca_on_treePath tree root u v c hc)
  rw [D_T_comm tree c u] at hu
  linarith

theorem readSignedTreeGap_treeDistance {G : Multigraph} (tree : SpanningTree G)
    (root : Fin G.n) (index : TreeQueryIndex (rootedTreeAsForest (rootedOfTree tree root)))
    (rootDistances : Fin G.n → ℝ) (hd : ∀ v, rootDistances v = D_T tree root v)
    (u v c : Fin G.n)
    (hc : (rootedTreeAsForest (rootedOfTree tree root)).lca u v = some c) :
    (readSignedTreeGap index rootDistances u v).val.val = D_T tree u v := by
  rw [readSignedTreeGap_denote index rootDistances u v c hc, hd u, hd v, hd c]
  exact rootedTreeDistance_lca_formula tree root u v c hc

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : SSSP.Routing.RouteCertificate (projectedPivotGraph D))

/-- The supplied root-distance registers are exactly the already computed
owner-tree upper bounds. The signed query therefore realizes the physical
family gap, without extracting a real number by subtraction. -/
theorem readSignedOwnerGap_correct
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀ v, rootDistances v = auxR D cert v) (u v c : Fin (auxGraph D cert).n)
    (hc : (auxRootedForest D cert).lca u v = some c) :
    (readSignedTreeGap index rootDistances u v).val.val = D_T (auxMST D cert) u v := by
  have hindex : auxRootedForest D cert =
      rootedTreeAsForest (rootedOfTree (auxMST D cert) (auxRoot D cert)) := rfl
  rw [readSignedTreeGap_denote index rootDistances u v c hc, hd u, hd v, hd c]
  have hformula := rootedTreeDistance_lca_formula (auxMST D cert) (auxRoot D cert) u v c
    (hindex ▸ hc)
  change D_T (auxMST D cert) (auxRoot D cert) u + D_T (auxMST D cert) (auxRoot D cert) v -
    2 * D_T (auxMST D cert) (auxRoot D cert) c = _ at hformula
  rw [D_T_comm (auxMST D cert) (auxRoot D cert) u,
    D_T_comm (auxMST D cert) (auxRoot D cert) v,
    D_T_comm (auxMST D cert) (auxRoot D cert) c] at hformula
  exact hformula

theorem ownerRootedForest_lca_exists (u v : Fin (auxGraph D cert).n) :
    ∃ c, (auxRootedForest D cert).lca u v = some c := by
  have hroot : ∀ x, (auxRootedForest D cert).IsAncestor (auxRoot D cert) x := by
    intro x
    exact (rootedTreeAsForest_ancestor _ _ _).mpr
      (rootedOfTree_isAncestor_root (auxMST D cert) (auxRoot D cert) x)
  have hs := ((auxRootedForest D cert).sameComponent_iff_exists_common u v).mpr
    ⟨auxRoot D cert, hroot u, hroot v⟩
  have hn : (auxRootedForest D cert).lca u v ≠ none := by
    intro he
    exact ((auxRootedForest D cert).lca_eq_none_iff u v).mp he hs
  exact Option.ne_none_iff_exists'.mp hn

theorem readSignedOwnerGap_all
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀ v, rootDistances v = auxR D cert v) (u v : Fin (auxGraph D cert).n) :
    (readSignedTreeGap index rootDistances u v).val.val = D_T (auxMST D cert) u v := by
  obtain ⟨c,hc⟩ := ownerRootedForest_lca_exists D cert u v
  exact readSignedOwnerGap_correct D cert index rootDistances hd u v c hc

end SSSP.Auxiliary
