import SSSP.Outer.TreeBottleneckCorrectness
import SSSP.Outer.BlockTableConstruction
import SSSP.Primitives.DependentTableValues

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

/-- An implemented undirected block closure. Nonloop internal arcs must be
represented locally; self loops need no tree edge because relaxation against
one's own label cannot improve it. -/
structure EmbeddedTreeBlock (G : WeightedDigraph) (region : Fin G.k → Prop) where
  graph : Multigraph
  tree : SpanningTree graph
  isMST : tree.IsMST
  root : Fin graph.n
  rooted : RootedWeightedTree tree root := (buildRootedWeightedTree tree root).val
  embed : Fin graph.n → Fin G.k
  injective : Function.Injective embed
  range_iff : ∀ v, region v ↔ ∃ i, embed i = v
  local_arc : ∀ i j e, graph.EdgeStep i j e → (embed j, graph.w e) ∈ G.adj (embed i)
  internal_arc : ∀ u v w, region u → region v → (v,w) ∈ G.adj u →
    ∃ i j e, embed i = u ∧ embed j = v ∧ graph.EdgeStep i j e ∧ graph.w e = w

namespace EmbeddedTreeBlock
variable {G : WeightedDigraph} {region : Fin G.k → Prop} (N : EmbeddedTreeBlock G region)

noncomputable def readLocalSeed (labels : Fin G.k → WithTop ℝ) (i : Fin N.graph.n) : Comp (WithTop ℝ) :=
  Comp.bind (Comp.emit .arrayRead (N.embed i)) fun vertex => Comp.emit .arrayRead (labels vertex)

@[simp] theorem readLocalSeed_val (labels : Fin G.k → WithTop ℝ) (i : Fin N.graph.n) :
    (N.readLocalSeed labels i).val=labels (N.embed i) := rfl
@[simp] theorem readLocalSeed_cost (labels : Fin G.k → WithTop ℝ) (i : Fin N.graph.n) :
    (N.readLocalSeed labels i).cost=2 := rfl

noncomputable def buildLocalSeeds (labels : Fin G.k → WithTop ℝ) : Comp (Fin N.graph.n → WithTop ℝ) :=
  buildDependentTable (N.readLocalSeed labels)

@[simp] theorem buildLocalSeeds_val (labels : Fin G.k → WithTop ℝ) (i : Fin N.graph.n) :
    (N.buildLocalSeeds labels).val i=labels (N.embed i) := by
  rw [buildLocalSeeds,buildDependentTable_val,readLocalSeed_val]
@[simp] theorem buildLocalSeeds_cost (labels : Fin G.k → WithTop ℝ) :
    (N.buildLocalSeeds labels).cost=4*N.graph.n := by
  rw [buildLocalSeeds,buildDependentTable_cost]
  simp only [readLocalSeed_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega

noncomputable def solveLocal (labels : Fin G.k → WithTop ℝ) :=
  Comp.bind (N.buildLocalSeeds labels) fun seed =>
    buildAndPropagateTree N.rooted.forest N.rooted.weight
      (fun v => by rw [N.rooted.weight_eq];exact canonicalParentWeight_nonneg N.tree N.root v) seed

private theorem rootedWeightedTree_unique {H : Multigraph} {T : SpanningTree H} {root : Fin H.n}
    (a b : RootedWeightedTree T root) : a=b := by
  rcases a with ⟨fa,hfa,wa,hwa⟩
  rcases b with ⟨fb,hfb,wb,hwb⟩
  subst fa
  subst fb
  subst wa
  subst wb
  rfl

 theorem solveLocal_val_eq_treeBottleneck (labels : Fin G.k → WithTop ℝ) :
    (N.solveLocal labels).val=(treeBottleneck N.graph N.tree N.root (fun i => labels (N.embed i))).val := by
  have hs : (N.buildLocalSeeds labels).val=(fun i => labels (N.embed i)) :=
    funext (N.buildLocalSeeds_val labels)
  have hr := rootedWeightedTree_unique N.rooted (buildRootedWeightedTree N.tree N.root).val
  unfold solveLocal treeBottleneck
  simp only [Comp.bind_val']
  rw [hs]
  exact congrArg (fun rooted : RootedWeightedTree N.tree N.root =>
    (buildAndPropagateTree rooted.forest rooted.weight
      (fun v => by rw [rooted.weight_eq];exact canonicalParentWeight_nonneg N.tree N.root v)
      (fun i => labels (N.embed i))).val) hr

 theorem solveLocal_correct (labels : Fin G.k → WithTop ℝ) (hn : ∀v,0≤labels v)
    (v : Fin N.graph.n) (lo : WithTop ℝ) :
    lo≤(N.solveLocal labels).val v ↔ ∀s,lo≤max (labels (N.embed s)) (b_T N.tree s v : WithTop ℝ) := by
  rw [N.solveLocal_val_eq_treeBottleneck]
  exact treeBottleneck_correct N.tree N.root _ (fun i => hn (N.embed i)) v lo

 theorem solveLocal_cost (labels : Fin G.k → WithTop ℝ) :
    (N.solveLocal labels).cost≤56*N.graph.n+2 := by
  have hs := N.buildLocalSeeds_cost labels
  have hp := buildAndPropagateTree_cost N.rooted.forest N.rooted.weight
    (fun v => by rw [N.rooted.weight_eq];exact canonicalParentWeight_nonneg N.tree N.root v)
    (N.buildLocalSeeds labels).val
  unfold solveLocal
  rw [Comp.bind_cost']
  omega

noncomputable def close (labels : Fin G.k → WithTop ℝ) : Comp (Fin G.k → WithTop ℝ) :=
  let localResult := N.solveLocal labels
  Comp.bind localResult fun values =>
    scatterBlockLabels N.embed values (List.finRange N.graph.n) labels

 theorem solveLocal_le_seed (labels : Fin G.k → WithTop ℝ) (i : Fin N.graph.n) :
    (N.solveLocal labels).val i ≤ labels (N.embed i) := by
  let rooted := N.rooted
  let seeds := N.buildLocalSeeds labels
  have h := buildAndPropagateTree_correct rooted.forest rooted.weight
    (fun v => by rw [rooted.weight_eq];exact canonicalParentWeight_nonneg N.tree N.root v) seeds.val
  let network := (buildRootedBottleneckNetwork rooted.forest rooted.weight
    (fun v => by rw [rooted.weight_eq];exact canonicalParentWeight_nonneg N.tree N.root v)).val
  have hi := (h i ((N.solveLocal labels).val i)).mp (le_refl _) i
    (@WeightedDigraph.Walk.nil network.fullGraph i)
  simpa only [seeds,N.buildLocalSeeds_val,carryBottleneck] using hi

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
  exact (N.solveLocal_correct labels hn i 0).mpr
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
  have hs := N.solveLocal_correct labels hn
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
  by_cases hsame : u=v
  · subst v
    exact le_max_left _ _
  have hne : u≠v := hsame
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
  apply (N.solveLocal_correct labels hn j lo).mpr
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
  have ht := N.solveLocal_cost labels
  have hsc := scatterBlockLabels_cost N.embed (N.solveLocal labels).val (List.finRange N.graph.n) labels
  have hc : (N.close labels).cost = (N.solveLocal labels).cost +
      (scatterBlockLabels N.embed (N.solveLocal labels).val (List.finRange N.graph.n) labels).cost :=
    Comp.bind_cost' _ _
  rw [List.length_finRange] at hsc
  omega

end EmbeddedTreeBlock
end SSSP.Outer
