import SSSP.Outer.StoredAugmentedQuotientEdges
import SSSP.Primitives.DirectedAdjacency
import SSSP.Outer.DAGPropagation
import SSSP.Outer.OuterBottleneckConstruction

/-! Build and process the quotient from the returned arc array and numeric
state-to-block cache. Canonical quotient IDs occur only in correctness proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data) (partition : StoredAugmentedBlockPartition data)

noncomputable def buildStoredAugmentedQuotientGraph : Comp Digraph :=
  Comp.bind (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)) fun edges =>
    buildDirectedGraph StoredBlockQuotientEdge.source StoredBlockQuotientEdge.target edges

noncomputable abbrev storedAugmentedQuotientGraph : Digraph :=
  (buildStoredAugmentedQuotientGraph network partition).val

theorem storedAugmentedQuotientGraph_adj (x y : Fin partition.size) :
    y ∈ (storedAugmentedQuotientGraph network partition).adj x ↔
      x ≠ y ∧ ∃ e : Fin network.arcs.size, network.arcs[e.val].kind.isMacro = false ∧
        partition.stateBlock network.arcs[e.val].source = x ∧
        partition.stateBlock network.arcs[e.val].target = y := by
  change y ∈ (buildDirectedAdjacency StoredBlockQuotientEdge.source StoredBlockQuotientEdge.target
    (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)).val).val x ↔ _
  rw [buildDirectedAdjacency_mem, scanStoredAugmentedQuotientEdges_val]
  constructor
  · rintro ⟨r, hr, hx, hy⟩
    obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hr
    obtain ⟨hm, hs, ht, _, hne⟩ := (storedAugmentedQuotientEdgeSpec_some network partition e r).mp he
    exact ⟨by simpa only [hx, hy] using hne, e, hm, hs.symm.trans hx, ht.symm.trans hy⟩
  · rintro ⟨hne, e, hm, hs, ht⟩
    let r : StoredBlockQuotientEdge partition.size network.arcs.size := ⟨x, y, e⟩
    refine ⟨r, List.mem_filterMap.mpr ⟨e, List.mem_finRange e, ?_⟩, rfl, rfl⟩
    exact (storedAugmentedQuotientEdgeSpec_some network partition e r).mpr
      ⟨hm, hs.symm, ht.symm, rfl, hne⟩

theorem storedAugmentedQuotientGraph_canonical_adj (x y : Fin partition.size) :
    y ∈ (storedAugmentedQuotientGraph network partition).adj x ↔
      partition.canonicalEquiv y ∈ (augBlockQuotientDigraph D cert hmst).adj
        (partition.canonicalEquiv x) := by
  have hstate : ∀ i : Fin data.size,
      partition.canonicalEquiv (partition.stateBlock i) = augBlockOf D cert hmst (data.index.symm i) := by
    intro i
    simpa only [Equiv.apply_symm_apply] using partition.canonicalEquiv_block (data.index.symm i)
  rw [storedAugmentedQuotientGraph_adj, mem_augBlockQuotient_adj_iff]
  constructor
  · rintro ⟨hne, e, hm, hs, ht⟩
    refine ⟨fun h => hne (partition.canonicalEquiv.injective h),
      data.index.symm network.arcs[e.val].source, data.index.symm network.arcs[e.val].target,
      network.arcs[e.val].kind, ?_, ?_, network.arcs[e.val].valid, hm⟩
    · exact (hstate _).symm.trans (congrArg partition.canonicalEquiv hs)
    · exact (hstate _).symm.trans (congrArg partition.canonicalEquiv ht)
  · rintro ⟨hne, a, c, kind, ha, hc, hvalid, hm⟩
    obtain ⟨e, hs, ht, hk⟩ := network.complete a c kind hvalid
    refine ⟨fun h => hne (congrArg partition.canonicalEquiv h), e, hk ▸ hm, ?_, ?_⟩
    · apply partition.canonicalEquiv.injective
      rw [hs, partition.canonicalEquiv_block, ha]
    · apply partition.canonicalEquiv.injective
      rw [ht, partition.canonicalEquiv_block, hc]

noncomputable def storedQuotientWalkToCanonical :
    ∀ {x y : Fin partition.size}, (storedAugmentedQuotientGraph network partition).Walk x y →
      (augBlockQuotientDigraph D cert hmst).Walk (partition.canonicalEquiv x) (partition.canonicalEquiv y)
  | _, _, .nil _ => .nil _
  | _, _, .cons he rest => .cons
      ((storedAugmentedQuotientGraph_canonical_adj network partition _ _).mp he)
      (storedQuotientWalkToCanonical rest)

theorem storedQuotientWalkToCanonical_edges : ∀ {x y : Fin partition.size}
    (p : (storedAugmentedQuotientGraph network partition).Walk x y),
    (storedQuotientWalkToCanonical network partition p).edges = p.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ rest => congrArg (· + 1) (storedQuotientWalkToCanonical_edges rest)

theorem storedAugmentedQuotientGraph_isDAG : (storedAugmentedQuotientGraph network partition).IsDAG := by
  intro v p
  rw [← storedQuotientWalkToCanonical_edges network partition p]
  exact augmentedBlockQuotient_isDAG D cert hmst _ _

noncomputable def canonicalWalkToStoredQuotient :
    ∀ {x y : Fin (augNumBlocks D cert hmst)}, (augBlockQuotientDigraph D cert hmst).Walk x y →
      (storedAugmentedQuotientGraph network partition).Walk
        (partition.canonicalEquiv.symm x) (partition.canonicalEquiv.symm y)
  | _, _, .nil x => .nil _
  | _, _, @Digraph.Walk.cons _ x y z he rest => .cons
      ((storedAugmentedQuotientGraph_canonical_adj network partition
        (partition.canonicalEquiv.symm x) (partition.canonicalEquiv.symm y)).mpr
        (Eq.mpr (congrArg₂ (fun a c : Fin (augNumBlocks D cert hmst) =>
          c ∈ (augBlockQuotientDigraph D cert hmst).adj a)
          (partition.canonicalEquiv.apply_symm_apply x)
          (partition.canonicalEquiv.apply_symm_apply y)) he))
      (canonicalWalkToStoredQuotient rest)

theorem storedAugmentedQuotientGraph_reachable (x y : Fin partition.size) :
    (storedAugmentedQuotientGraph network partition).Reachable x y ↔
      (augBlockQuotientDigraph D cert hmst).Reachable
        (partition.canonicalEquiv x) (partition.canonicalEquiv y) := by
  constructor
  · rintro ⟨p⟩; exact ⟨storedQuotientWalkToCanonical network partition p⟩
  · rintro ⟨p⟩
    simpa only [Equiv.symm_apply_apply] using
      (show (storedAugmentedQuotientGraph network partition).Reachable
        (partition.canonicalEquiv.symm (partition.canonicalEquiv x))
        (partition.canonicalEquiv.symm (partition.canonicalEquiv y)) from
          ⟨canonicalWalkToStoredQuotient network partition p⟩)

theorem storedAugmentedQuotientGraph_augReachable (x y : AugState D cert hmst) :
    (storedAugmentedQuotientGraph network partition).Reachable
      (partition.stateBlock (data.index x)) (partition.stateBlock (data.index y)) ↔
      AugMacroFreeReachable D cert hmst x y := by
  rw [storedAugmentedQuotientGraph_reachable, partition.canonicalEquiv_block,
    partition.canonicalEquiv_block]
  exact augBlockQuotient_reachable_iff D cert hmst x y

noncomputable def buildStoredAugmentedReverseQuotientGraph : Comp Digraph :=
  Comp.bind (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)) fun edges =>
    buildDirectedGraph StoredBlockQuotientEdge.target StoredBlockQuotientEdge.source edges

noncomputable abbrev storedAugmentedReverseQuotientGraph : Digraph :=
  (buildStoredAugmentedReverseQuotientGraph network partition).val

theorem storedAugmentedReverseQuotientGraph_adj (x y : Fin partition.size) :
    y ∈ (storedAugmentedReverseQuotientGraph network partition).adj x ↔
      x ∈ (storedAugmentedQuotientGraph network partition).adj y := by
  change y ∈ (buildDirectedAdjacency StoredBlockQuotientEdge.target StoredBlockQuotientEdge.source
    (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)).val).val x ↔
    x ∈ (buildDirectedAdjacency StoredBlockQuotientEdge.source StoredBlockQuotientEdge.target
    (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)).val).val y
  rw [buildDirectedAdjacency_mem, buildDirectedAdjacency_mem]
  constructor <;> rintro ⟨e, he, hx, hy⟩ <;> exact ⟨e, he, hy, hx⟩

theorem storedAugmentedReverseQuotientGraph_canonical_adj (x y : Fin partition.size) :
    y ∈ (storedAugmentedReverseQuotientGraph network partition).adj x ↔
      partition.canonicalEquiv y ∈ (builtOuterReverseQuotient D cert hmst).adj
        (partition.canonicalEquiv x) := by
  rw [storedAugmentedReverseQuotientGraph_adj, storedAugmentedQuotientGraph_canonical_adj,
    builtOuterReverseQuotient_adj]

noncomputable def storedReverseQuotientWalkToCanonical :
    ∀ {x y : Fin partition.size}, (storedAugmentedReverseQuotientGraph network partition).Walk x y →
      (builtOuterReverseQuotient D cert hmst).Walk (partition.canonicalEquiv x) (partition.canonicalEquiv y)
  | _, _, .nil _ => .nil _
  | _, _, .cons he rest => .cons
      ((storedAugmentedReverseQuotientGraph_canonical_adj network partition _ _).mp he)
      (storedReverseQuotientWalkToCanonical rest)

theorem storedReverseQuotientWalkToCanonical_edges : ∀ {x y : Fin partition.size}
    (p : (storedAugmentedReverseQuotientGraph network partition).Walk x y),
    (storedReverseQuotientWalkToCanonical network partition p).edges = p.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ rest => congrArg (· + 1) (storedReverseQuotientWalkToCanonical_edges rest)

theorem storedAugmentedReverseQuotientGraph_isDAG :
    (storedAugmentedReverseQuotientGraph network partition).IsDAG := by
  intro v p
  rw [← storedReverseQuotientWalkToCanonical_edges network partition p]
  exact builtOuterReverseQuotient_isDAG D cert hmst _ _

noncomputable def canonicalWalkToStoredReverseQuotient :
    ∀ {x y : Fin (augNumBlocks D cert hmst)}, (builtOuterReverseQuotient D cert hmst).Walk x y →
      (storedAugmentedReverseQuotientGraph network partition).Walk
        (partition.canonicalEquiv.symm x) (partition.canonicalEquiv.symm y)
  | _, _, .nil x => .nil _
  | _, _, @Digraph.Walk.cons _ x y z he rest => .cons
      ((storedAugmentedReverseQuotientGraph_canonical_adj network partition
        (partition.canonicalEquiv.symm x) (partition.canonicalEquiv.symm y)).mpr
        (Eq.mpr (congrArg₂ (fun a c : Fin (augNumBlocks D cert hmst) =>
          c ∈ (builtOuterReverseQuotient D cert hmst).adj a)
          (partition.canonicalEquiv.apply_symm_apply x)
          (partition.canonicalEquiv.apply_symm_apply y)) he))
      (canonicalWalkToStoredReverseQuotient rest)

theorem storedAugmentedReverseQuotientGraph_reachable (x y : Fin partition.size) :
    (storedAugmentedReverseQuotientGraph network partition).Reachable x y ↔
      (augBlockQuotientDigraph D cert hmst).Reachable
        (partition.canonicalEquiv y) (partition.canonicalEquiv x) := by
  rw [← builtOuterReverseQuotient_reachable_iff]
  constructor
  · rintro ⟨p⟩; exact ⟨storedReverseQuotientWalkToCanonical network partition p⟩
  · rintro ⟨p⟩
    simpa only [Equiv.symm_apply_apply] using
      (show (storedAugmentedReverseQuotientGraph network partition).Reachable
        (partition.canonicalEquiv.symm (partition.canonicalEquiv x))
        (partition.canonicalEquiv.symm (partition.canonicalEquiv y)) from
          ⟨canonicalWalkToStoredReverseQuotient network partition p⟩)

theorem storedAugmentedReverseQuotientGraph_augReachable (x y : AugState D cert hmst) :
    (storedAugmentedReverseQuotientGraph network partition).Reachable
      (partition.stateBlock (data.index x)) (partition.stateBlock (data.index y)) ↔
      AugMacroFreeReachable D cert hmst y x := by
  rw [storedAugmentedReverseQuotientGraph_reachable, partition.canonicalEquiv_block,
    partition.canonicalEquiv_block]
  exact augBlockQuotient_reachable_iff D cert hmst y x

theorem buildStoredAugmentedQuotientGraph_cost :
    (buildStoredAugmentedQuotientGraph network partition).cost ≤ partition.size + 19 * network.arcs.size := by
  have hs := scanStoredAugmentedQuotientEdges_cost network partition (List.finRange network.arcs.size)
  have hl : (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)).val.length ≤
      network.arcs.size := by
    rw [scanStoredAugmentedQuotientEdges_val]
    exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n := network.arcs.size))
  simp only [List.length_finRange] at hs
  simp only [buildStoredAugmentedQuotientGraph, Comp.bind_cost', buildDirectedGraph_cost]
  omega

theorem storedAugmentedQuotientGraph_arcs_le :
    (storedAugmentedQuotientGraph network partition).l ≤ network.arcs.size := by
  change (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)).val.length ≤ _
  rw [scanStoredAugmentedQuotientEdges_val]
  exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n := network.arcs.size))

theorem storedAugmentedReverseQuotientGraph_arcs_le :
    (storedAugmentedReverseQuotientGraph network partition).l ≤ network.arcs.size := by
  change (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)).val.length ≤ _
  rw [scanStoredAugmentedQuotientEdges_val]
  exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n := network.arcs.size))

theorem buildStoredAugmentedReverseQuotientGraph_cost :
    (buildStoredAugmentedReverseQuotientGraph network partition).cost ≤ partition.size + 19 * network.arcs.size := by
  have hs := scanStoredAugmentedQuotientEdges_cost network partition (List.finRange network.arcs.size)
  have hl := storedAugmentedReverseQuotientGraph_arcs_le network partition
  change (scanStoredAugmentedQuotientEdges network partition (List.finRange network.arcs.size)).val.length ≤ _ at hl
  simp only [List.length_finRange] at hs
  simp only [buildStoredAugmentedReverseQuotientGraph, Comp.bind_cost', buildDirectedGraph_cost]
  omega

noncomputable def propagateStoredAugmentedQuotient (seed : Fin partition.size → WithTop ℝ) :
    Comp (Fin partition.size → WithTop ℝ) :=
  let graph := buildStoredAugmentedQuotientGraph network partition
  let out := propagateDAGMin graph.val (storedAugmentedQuotientGraph_isDAG network partition) seed
  {val := out.val, trace := graph.trace ++ out.trace}

theorem propagateStoredAugmentedQuotient_correct (seed : Fin partition.size → WithTop ℝ)
    (v : Fin partition.size) (lo : WithTop ℝ) :
    lo ≤ (propagateStoredAugmentedQuotient network partition seed).val v ↔
      ∀ s, (storedAugmentedQuotientGraph network partition).Reachable s v → lo ≤ seed s :=
  propagateDAGMin_correct _ (storedAugmentedQuotientGraph_isDAG network partition) seed v lo

end SSSP.Outer
