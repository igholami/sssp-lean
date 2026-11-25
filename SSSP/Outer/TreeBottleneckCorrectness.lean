import SSSP.Outer.TreeEdgeWeights

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local

noncomputable abbrev canonicalTreeNetwork {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) : WeightedDigraph :=
  (buildRootedBottleneckNetwork (rootedOfTree T root) (canonicalParentWeight T root)
    (canonicalParentWeight_nonneg T root)).val.fullGraph

theorem canonicalTreeNetwork_mem {G : Multigraph} (T : SpanningTree G) (root u v : Fin G.n) (w : ℝ) :
    (v,w) ∈ (canonicalTreeNetwork T root).adj u ↔
      ∃ e ∈ T.edges, G.EdgeStep u v e ∧ w = G.w e := by
  change (v,w) ∈ (buildRootedBottleneckNetwork (rootedOfTree T root) (canonicalParentWeight T root)
    (canonicalParentWeight_nonneg T root)).val.fullGraph.adj u ↔ _
  rw [preparedTreeNetwork_mem]
  constructor
  · rintro (⟨hp,hw⟩ | ⟨hp,hw⟩)
    · obtain ⟨e,he,hs,_,_,_⟩ := treeParent_some_spec T root u v hp
      exact ⟨e,he,hs,hw.trans (canonicalParentWeight_eq_of_treeEdge T root u v e hp he hs)⟩
    · obtain ⟨e,he,hs,_,_,_⟩ := treeParent_some_spec T root v u hp
      exact ⟨e,he,G.edgeStep_symm hs,hw.trans (canonicalParentWeight_eq_of_treeEdge T root v u e hp he hs)⟩
  · rintro ⟨e,he,hs,hw⟩
    rcases rootedOfTree_edge_orient T root he hs with hp | hp
    · exact Or.inl ⟨hp,hw.trans (canonicalParentWeight_eq_of_treeEdge T root u v e hp he hs).symm⟩
    · exact Or.inr ⟨hp,hw.trans (canonicalParentWeight_eq_of_treeEdge T root v u e hp he (G.edgeStep_symm hs)).symm⟩

theorem selectedWalk_lift {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    {s v : Fin G.n} (p : G.Walk s v) (hu : WalkUsesOnly T.edges p) :
    ∃ q : (canonicalTreeNetwork T root).Walk s v,
      ∀ a : WithTop ℝ, (0 : WithTop ℝ) ≤ a →
        carryBottleneck q a = max a (p.maxEdge : WithTop ℝ) := by
  induction p with
  | nil s =>
    refine ⟨WeightedDigraph.Walk.nil (G := canonicalTreeNetwork T root) s, ?_⟩
    intro a ha
    simpa only [carryBottleneck, Multigraph.Walk.maxEdge, WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons s mid v e hs rest ih =>
    obtain ⟨q,hq⟩ := ih hu.2
    refine ⟨WeightedDigraph.Walk.cons (G := canonicalTreeNetwork T root) (G.w e) ((canonicalTreeNetwork_mem T root s mid _).mpr ⟨e,hu.1,hs,rfl⟩) q, ?_⟩
    intro a ha
    simp only [carryBottleneck]
    rw [hq _ (ha.trans (le_max_left _ _))]
    simp only [Multigraph.Walk.maxEdge, WithTop.coe_max, max_assoc]

theorem networkWalk_project {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    {s v : Fin G.n} (q : (canonicalTreeNetwork T root).Walk s v) :
    ∃ p : G.Walk s v, WalkUsesOnly T.edges p ∧
      ∀ a : WithTop ℝ, (0 : WithTop ℝ) ≤ a →
        carryBottleneck q a = max a (p.maxEdge : WithTop ℝ) := by
  induction q using @WeightedDigraph.Walk.rec (canonicalTreeNetwork T root) with
  | nil s =>
    refine ⟨.nil s, trivial, ?_⟩
    intro a ha
    simpa only [carryBottleneck, Multigraph.Walk.maxEdge, WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons s mid v w hm rest ih =>
    obtain ⟨e,he,hs,hw⟩ := (canonicalTreeNetwork_mem T root s mid w).mp hm
    obtain ⟨p,hp,hcarry⟩ := ih
    refine ⟨.cons e hs p, ⟨he,hp⟩, ?_⟩
    intro a ha
    simp only [carryBottleneck]
    rw [hcarry _ (ha.trans (le_max_left _ _)), hw]
    simp only [Multigraph.Walk.maxEdge, WithTop.coe_max, max_assoc]

theorem tree_bottleneck_le_selected_walk {G : Multigraph} (T : SpanningTree G)
    {s v : Fin G.n} (p : G.Walk s v) (hu : WalkUsesOnly T.edges p) : b_T T s v ≤ p.maxEdge := by
  have heq := treePath_unique T p.toPath.1 p.toPath.2.1 (walkUsesOnly_toPath p hu)
  rw [b_T, ← heq]
  exact walk_maxEdge_toPath_le p

/-- Exact tree bottleneck transform. Nonnegative seeds are required because
an empty tree path has bottleneck zero. -/
theorem treeBottleneck_correct {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    (seed : Fin G.n → WithTop ℝ) (hseed : ∀ s, (0 : WithTop ℝ) ≤ seed s) (v : Fin G.n) (lo : WithTop ℝ) :
    lo ≤ (treeBottleneck G T root seed).val v ↔
      ∀ s, lo ≤ max (seed s) (b_T T s v : WithTop ℝ) := by
  unfold treeBottleneck
  simp only [Comp.bind_val']
  generalize hg : (buildRootedWeightedTree T root).val = rooted
  rcases rooted with ⟨forest, hforest, weight, hweight⟩
  subst forest
  subst weight
  rw [buildAndPropagateTree_correct]
  change (∀ s (q : (canonicalTreeNetwork T root).Walk s v), lo ≤ carryBottleneck q (seed s)) ↔ _
  constructor
  · intro h s
    obtain ⟨q,hq⟩ := selectedWalk_lift T root (treePath T s v) (treePath_usesOnly T s v)
    simpa only [hq _ (hseed s), b_T] using h s q
  · intro h s q
    obtain ⟨p,hp,hcarry⟩ := networkWalk_project T root q
    rw [hcarry _ (hseed s)]
    exact (h s).trans (max_le_max (le_refl _) (WithTop.coe_le_coe.mpr (tree_bottleneck_le_selected_walk T p hp)))

end SSSP.Outer
