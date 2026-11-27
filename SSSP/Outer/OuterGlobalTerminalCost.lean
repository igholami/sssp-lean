import SSSP.Outer.OuterGlobalTerminals
import SSSP.Outer.StoredOuterPartCost

/-! Implementation bounds for the global-terminal contraction. All selected
MST IDs, union-find operations, representative packing and member buckets are
included in the returned computation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterBlockSelections buildDenseComponentPartition
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

theorem outerBlockSelections_selected_le (trees : OuterBlockSelections D cert hmst) :
    (∑ B : Fin (outerRadialParams D cert hmst).numBlocks, (trees B).selected.length) ≤ 4*G.n := by
  let P := outerRadialParams D cert hmst
  calc
    _ ≤ ∑ B : Fin P.numBlocks, blockSize P B := by
      apply Finset.sum_le_sum
      intro B _
      have hc := (trees B).tree.card_edges (blockSize_pos P B)
      have hlen : (trees B).selected.length = (trees B).tree.edges.card := by
        rw [← (trees B).selected_spec, List.toFinset_card_of_nodup (trees B).selected_nodup]
      change (trees B).tree.edges.card+1 = blockSize P B at hc
      omega
    _ = Fintype.card (StateVertex P) := sum_blockSize_eq P
    _ ≤ _ := P.card_stateVertex_le

variable (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)

theorem readOuterGlobalPartEdges_cost (trees : OuterBlockSelections D cert hmst)
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (readOuterGlobalPartEdges p index parts trees blocks).cost ≤
      2*blocks.length+11*(blocks.map fun B => (trees B).selected.length).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [readOuterGlobalPartEdges, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
    cases hf : p.inputs.aligned B <;>
      simp only [hf, Bool.false_eq_true, ite_false, ite_true, Comp.pure_cost, Comp.pure_val,
        appendPartEdgeRecords_cost, readOuterGlobalBlockEdges_cost, readOuterGlobalBlockEdges_val,
        List.length_map, List.length_nil, List.length_cons, List.map_cons, List.sum_cons]
    all_goals nlinarith

theorem readOuterGlobalPartEdges_length (trees : OuterBlockSelections D cert hmst)
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (readOuterGlobalPartEdges p index parts trees blocks).val.length ≤
      (blocks.map fun B => (trees B).selected.length).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [readOuterGlobalPartEdges, Comp.bind_val', Comp.emit_val, appendPartEdgeRecords_val]
    cases hf : p.inputs.aligned B <;>
      simp only [hf, Bool.false_eq_true, ite_false, ite_true, Comp.pure_val, List.length_append,
        readOuterGlobalBlockEdges_val, List.length_map, List.length_nil, List.map_cons, List.sum_cons]
    all_goals omega

theorem readOuterGlobalPartEdges_cost_linear (trees : OuterBlockSelections D cert hmst) :
    (readOuterGlobalPartEdges p index parts trees (List.finRange _)).cost ≤ 52*G.n := by
  have hc := readOuterGlobalPartEdges_cost p index parts trees (List.finRange _)
  rw [List.length_finRange, ← List.ofFn_eq_map, List.sum_ofFn] at hc
  have hs := outerBlockSelections_selected_le trees
  have hn := outer_numBlocks_le D cert hmst
  nlinarith

theorem readOuterGlobalPartEdges_length_linear (trees : OuterBlockSelections D cert hmst) :
    (readOuterGlobalPartEdges p index parts trees (List.finRange _)).val.length ≤ 4*G.n := by
  have hc := readOuterGlobalPartEdges_length p index parts trees (List.finRange _)
  rw [← List.ofFn_eq_map, List.sum_ofFn] at hc
  exact hc.trans (outerBlockSelections_selected_le trees)

theorem buildOuterGlobalTerminals_cost :
    ((buildOuterGlobalTerminals p index parts).cost : ℝ) ≤
      210000*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let trees := buildOuterBlockSelections D cert hmst
  let edges := readOuterGlobalPartEdges p index parts trees.val (List.finRange _)
  let components := buildDenseComponentPartition edges.val
  let members := buildBuckets components.val.part id (List.finRange parts.size)
  have htree := buildOuterBlockSelections_cost D cert hmst
  have hscan := readOuterGlobalPartEdges_cost_linear p index parts trees.val
  have hlen := readOuterGlobalPartEdges_length_linear p index parts trees.val
  have hpos : 1 ≤ parts.size := by
    have hv := (parts.part (index (.ord ((outerRadialParams D cert hmst).inNativeState ⟨0,G.n_pos⟩)))).isLt
    omega
  have hcomp := buildDenseComponentPartition_cost hpos edges.val
  have hmember := buildBuckets_cost components.val.part id (List.finRange parts.size)
  have hn : n ≤ 6*G.n := by
    have hh := outerStateGraph_N_le D cert hmst
    change Fintype.card (AugState D cert hmst) ≤ 6*G.n at hh
    simpa only [Fintype.card_congr index, Fintype.card_fin] using hh
  have hp : parts.size ≤ 6*G.n := parts.size_le.trans hn
  have ht := (tau_mono hp).trans (SSSP.Model.tau_six_mul_le G.n)
  have hpR : (parts.size : ℝ) ≤ 6*(G.n : ℝ) := by exact_mod_cast hp
  have hmul : (parts.size : ℝ)*tau parts.size ≤ 12*(G.n : ℝ)*tau G.n := by
    calc
      _ ≤ (6*(G.n : ℝ))*(2*tau G.n) :=
        mul_le_mul hpR ht (le_of_lt (tau_pos _)) (by positivity)
      _ = _ := by ring
  have hscanR : (edges.cost : ℝ) ≤ 52*(G.n : ℝ) := by exact_mod_cast hscan
  have hlenR : (edges.val.length : ℝ) ≤ 4*(G.n : ℝ) := by exact_mod_cast hlen
  have hmembN : members.cost ≤ 5*parts.size := by
    change members.cost = components.val.size+4*(List.finRange parts.size).length at hmember
    rw [List.length_finRange] at hmember
    have hh := components.val.size_le
    omega
  have hmembR : (members.cost : ℝ) ≤ 30*(G.n : ℝ) := by
    have hh : members.cost ≤ 30*G.n := hmembN.trans (by omega)
    exact_mod_cast hh
  have hcost : (buildOuterGlobalTerminals p index parts).cost =
      trees.cost+(edges.cost+components.cost+members.cost) := by
    unfold buildOuterGlobalTerminals
    rw [Comp.bind_cost']
    simp only [Comp.cost, List.length_append]
    simp only [trees, edges, components, members, Comp.cost, Nat.add_assoc]
  rw [hcost, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  change (trees.cost : ℝ)+(edges.cost+components.cost+members.cost) ≤ _
  change (trees.cost : ℝ) ≤ _ at htree
  change (components.cost : ℝ) ≤ _ at hcomp
  have htau := tau_ge_two G.n
  have hn0 : (0:ℝ) ≤ G.n := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ G.m := Nat.cast_nonneg _
  nlinarith

end SSSP.Outer
