import SSSP.Outer.TreeBottleneckCorrectness
import SSSP.Outer.BlockTableConstruction

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

/-- A concrete undirected block embedded in a global weighted state graph. -/
structure EmbeddedTreeBlock (G : WeightedDigraph) (region : Fin G.k → Prop) where
  graph : Multigraph
  tree : SpanningTree graph
  isMST : tree.IsMST
  root : Fin graph.n
  embed : Fin graph.n → Fin G.k
  injective : Function.Injective embed
  range_iff : ∀ v, region v ↔ ∃ i, embed i = v
  local_arc : ∀ i j e, graph.EdgeStep i j e → (embed j, graph.w e) ∈ G.adj (embed i)
  internal_arc : ∀ u v w, region u → region v → (v,w) ∈ G.adj u →
    ∃ i j e, embed i = u ∧ embed j = v ∧ graph.EdgeStep i j e ∧ graph.w e = w

namespace EmbeddedTreeBlock
variable {G : WeightedDigraph} {region : Fin G.k → Prop} (N : EmbeddedTreeBlock G region)

noncomputable def solveLocal (labels : Fin G.k → WithTop ℝ) :=
  treeBottleneck N.graph N.tree N.root (fun i => labels (N.embed i))

noncomputable def close (labels : Fin G.k → WithTop ℝ) : Comp (Fin G.k → WithTop ℝ) :=
  let localResult := N.solveLocal labels
  Comp.bind localResult fun values =>
    scatterBlockLabels N.embed values (List.finRange N.graph.n) labels

 theorem solveLocal_le_seed (labels : Fin G.k → WithTop ℝ) (i : Fin N.graph.n) :
    (N.solveLocal labels).val i ≤ labels (N.embed i) := by
  let rooted := (buildRootedWeightedTree N.tree N.root).val
  have h := buildAndPropagateTree_correct rooted.forest rooted.weight
    (fun v => by rw [rooted.weight_eq]; exact canonicalParentWeight_nonneg N.tree N.root v)
    (fun j => labels (N.embed j))
  let network := (buildRootedBottleneckNetwork rooted.forest rooted.weight
    (fun v => by rw [rooted.weight_eq]; exact canonicalParentWeight_nonneg N.tree N.root v)).val
  exact (h i ((N.solveLocal labels).val i)).mp (le_refl _) i
    (@WeightedDigraph.Walk.nil network.fullGraph i)

 theorem close_at (labels : Fin G.k → WithTop ℝ) (i : Fin N.graph.n) :
    (N.close labels).val (N.embed i) = (N.solveLocal labels).val i := by
  unfold close
  simp only [Comp.bind_val']
  exact scatterBlockLabels_hit N.embed N.injective _ _ _ i (List.mem_finRange i)

 theorem close_outside (labels : Fin G.k → WithTop ℝ) (v : Fin G.k) (hv : ¬ region v) :
    (N.close labels).val v = labels v := by
  unfold close
  simp only [Comp.bind_val']
  apply scatterBlockLabels_outside
  intro i _ he
  exact hv ((N.range_iff v).mpr ⟨i, he⟩)

 theorem close_mono (labels : Fin G.k → WithTop ℝ) : ∀ v, (N.close labels).val v ≤ labels v := by
  unfold close
  simp only [Comp.bind_val']
  exact scatterBlockLabels_preserves N.embed (N.solveLocal labels).val _
    (fun v d => d ≤ labels v) labels (fun _ => le_refl _) (fun i _ => N.solveLocal_le_seed labels i)

 theorem solveLocal_nonneg (labels : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ labels v)
    (i : Fin N.graph.n) : 0 ≤ (N.solveLocal labels).val i := by
  exact (treeBottleneck_correct N.tree N.root _ (fun j => hn (N.embed j)) i 0).mpr
    (fun j => (hn (N.embed j)).trans (le_max_left _ _))

 theorem close_nonneg (labels : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ labels v) :
    ∀ v, 0 ≤ (N.close labels).val v := by
  unfold close
  simp only [Comp.bind_val']
  exact scatterBlockLabels_preserves N.embed (N.solveLocal labels).val _
    (fun _ d => 0 ≤ d) labels hn (fun i _ => N.solveLocal_nonneg labels hn i)

 theorem solveLocal_closed (labels : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ labels v)
    (i j : Fin N.graph.n) (e : Fin N.graph.m) (he : N.graph.EdgeStep i j e) :
    (N.solveLocal labels).val j ≤ max ((N.solveLocal labels).val i) (N.graph.w e : WithTop ℝ) := by
  let value := (N.solveLocal labels).val
  have hs := treeBottleneck_correct N.tree N.root (fun i => labels (N.embed i))
    (fun i => hn (N.embed i))
  by_cases hw : value j ≤ (N.graph.w e : WithTop ℝ)
  · exact hw.trans (le_max_right _ _)
  · have hji : value j ≤ value i := by
      apply (hs i (value j)).mpr
      intro s
      have hv := (hs j (value j)).mp (le_refl _) s
      have htri : b_T N.tree s j ≤ max (b_T N.tree s i) (N.graph.w e) :=
        (b_T_triangle N.tree s i j).trans (max_le_max_left _ (mst_bottleneck_le_edge N.isMST he))
      have hv' : value j ≤ max (max (labels (N.embed s)) (b_T N.tree s i : WithTop ℝ))
          (N.graph.w e : WithTop ℝ) := by
        exact hv.trans (by
          simpa only [WithTop.coe_max, max_assoc] using
            max_le_max_left (labels (N.embed s)) (WithTop.coe_le_coe.mpr htri))
      exact (le_max_iff.mp hv').resolve_right hw
    exact hji.trans (le_max_left _ _)

 theorem close_internal (labels : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ labels v)
    (u v : Fin G.k) (w : ℝ) (hu : region u) (hv : region v) (he : (v,w) ∈ G.adj u) :
    (N.close labels).val v ≤ max ((N.close labels).val u) (w : WithTop ℝ) := by
  obtain ⟨i,j,e,hi,hj,hstep,hw⟩ := N.internal_arc u v w hu hv he
  subst u
  subst v
  have hh := N.solveLocal_closed labels hn i j e hstep
  simpa only [N.close_at, hw] using hh

noncomputable def liftLocalWalk : ∀ {s v : Fin N.graph.n},
    N.graph.Walk s v → G.Walk (N.embed s) (N.embed v)
  | _, _, .nil s => @WeightedDigraph.Walk.nil G (N.embed s)
  | _, _, .cons e he rest => .cons (N.graph.w e) (N.local_arc _ _ e he) (liftLocalWalk rest)

 theorem liftLocalWalk_carry_le {s v : Fin N.graph.n} (p : N.graph.Walk s v) (a : WithTop ℝ) :
    carryBottleneck (N.liftLocalWalk p) a ≤ max a (p.maxEdge : WithTop ℝ) := by
  induction p generalizing a with
  | nil => exact le_max_left _ _
  | cons e he rest ih =>
    simpa only [liftLocalWalk, carryBottleneck, Multigraph.Walk.maxEdge, WithTop.coe_max, max_assoc]
      using ih (max a (N.graph.w e : WithTop ℝ))

 theorem close_lower (seed labels : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ labels v)
    (hf : BottleneckLowerInv G seed labels) : BottleneckLowerInv G seed (N.close labels).val := by
  unfold close
  simp only [Comp.bind_val']
  apply scatterBlockLabels_preserves N.embed (N.solveLocal labels).val _
    (fun v d => ∀ lo, (∀ s (p : G.Walk s v), lo ≤ carryBottleneck p (seed s)) → lo ≤ d) labels hf
  intro j _ lo hlo
  apply (treeBottleneck_correct N.tree N.root _ (fun i => hn (N.embed i)) j lo).mpr
  intro i
  let p := treePath N.tree i j
  let w := (b_T N.tree i j : WithTop ℝ)
  by_cases hw : lo ≤ w
  · exact hw.trans (le_max_right _ _)
  · have hsource : lo ≤ labels (N.embed i) := by
      apply hf (N.embed i) lo
      intro s q
      have hh := hlo s (appendWeightedWalk q (N.liftLocalWalk p))
      have hu := N.liftLocalWalk_carry_le p (carryBottleneck q (seed s))
      have hb : lo ≤ max (carryBottleneck q (seed s)) w := by
        exact ((carryBottleneck_append q (N.liftLocalWalk p) (seed s)) ▸ hh).trans hu
      exact (le_max_iff.mp hb).resolve_right hw
    exact hsource.trans (le_max_left _ _)

 theorem close_cost (labels : Fin G.k → WithTop ℝ) : (N.close labels).cost ≤ 106 * N.graph.n + 4 := by
  have ht : (N.solveLocal labels).cost ≤ 103 * N.graph.n + 4 :=
    treeBottleneck_cost N.tree N.root (fun i => labels (N.embed i))
  have hsc := scatterBlockLabels_cost N.embed (N.solveLocal labels).val (List.finRange N.graph.n) labels
  have hc : (N.close labels).cost = (N.solveLocal labels).cost +
      (scatterBlockLabels N.embed (N.solveLocal labels).val (List.finRange N.graph.n) labels).cost :=
    Comp.bind_cost' _ _
  rw [List.length_finRange] at hsc
  omega

end EmbeddedTreeBlock
end SSSP.Outer
