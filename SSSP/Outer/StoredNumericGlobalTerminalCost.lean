import SSSP.Outer.StoredNumericGlobalTerminals

/-! Bounds for the executed terminal-contraction pass, derived from actual
MST edge cardinalities and the disjoint returned block-member rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (grid : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData grid)

 theorem numericSelectedEdgeCount_le :
    ∑B : Fin stars.blocks.size,(stars.trees B).selection.selected.length≤prep.special.size := by
  have hs : ∀B : Fin stars.blocks.size,(stars.trees B).selection.selected.length≤
      (stars.source.input.packing.inverse B).size := by
    intro B
    have hc := (stars.trees B).selection.tree.card_edges (stars.source.nonempty (stars.trees B).data)
    have hn := List.toFinset_card_of_nodup (stars.trees B).selection.selected_nodup
    rw [(stars.trees B).selection.selected_spec] at hn
    have hg := (stars.trees B).data.n_eq
    omega
  exact (Finset.sum_le_sum (fun B _ =>hs B)).trans stars.source.input.vertexCount_sum_le

 theorem readNumericGlobalPartEdges_length (blocks : List (Fin stars.blocks.size)) :
    (readNumericGlobalPartEdges grid parts blocks).val.length≤
      (blocks.map (fun B =>(stars.trees B).selection.selected.length)).sum := by
  rw [readNumericGlobalPartEdges_val,List.length_flatMap]
  apply List.sum_le_sum
  intro B hB
  split
  · simp
  · rw [readNumericGlobalBlockEdges_val,List.length_map]

 theorem readNumericGlobalPartEdges_full_length :
    (readNumericGlobalPartEdges grid parts (List.finRange stars.blocks.size)).val.length≤prep.special.size := by
  have h := readNumericGlobalPartEdges_length grid parts (List.finRange stars.blocks.size)
  have hs : ((List.finRange stars.blocks.size).map (fun B =>(stars.trees B).selection.selected.length)).sum=
      ∑B : Fin stars.blocks.size,(stars.trees B).selection.selected.length := by
    simp only [←List.sum_ofFn, List.ofFn_eq_map]
  rw [hs] at h
  exact h.trans (numericSelectedEdgeCount_le (stars:=stars))

 theorem buildStoredNumericGlobalTerminals_cost (hn : 1≤parts.components.size) :
    ((buildStoredNumericGlobalTerminals grid parts).cost : ℝ)≤
      300*((prep.special.size : ℝ)*tau prep.special.size) := by
  let edges := readNumericGlobalPartEdges grid parts (List.finRange stars.blocks.size)
  let components := buildDenseComponentPartition edges.val
  have he := readNumericGlobalPartEdges_cost grid parts (List.finRange stars.blocks.size)
  have hs : ((List.finRange stars.blocks.size).map (fun B =>(stars.trees B).selection.selected.length)).sum=
      ∑B : Fin stars.blocks.size,(stars.trees B).selection.selected.length := by
    simp only [←List.sum_ofFn,List.ofFn_eq_map]
  rw [List.length_finRange,hs] at he
  have hc := numericSelectedEdgeCount_le (stars:=stars)
  have hsize := stars.blocks.size_le
  have heN : edges.cost≤35*prep.special.size := by change edges.cost≤_ at he;omega
  have hlen := readNumericGlobalPartEdges_full_length grid parts
  have hcomp := buildDenseComponentPartition_cost hn edges.val
  have hparts := parts.components.size_le
  have htau := tau_mono hparts
  have hmul := mul_le_mul_of_nonneg_left htau (Nat.cast_nonneg parts.components.size : (0:ℝ)≤_)
  have hmul' := mul_le_mul_of_nonneg_right (show (parts.components.size : ℝ)≤prep.special.size by exact_mod_cast hparts)
    (tau_pos prep.special.size).le
  have ht := mul_le_mul_of_nonneg_left (tau_ge_two prep.special.size)
    (Nat.cast_nonneg prep.special.size : (0:ℝ)≤_)
  have hbucket : (buildBuckets components.val.part id (List.finRange parts.components.size)).cost≤5*prep.special.size := by
    rw [buildBuckets_cost,List.length_finRange]
    have h := components.val.size_le
    omega
  have hcost : (buildStoredNumericGlobalTerminals grid parts).cost=edges.cost+components.cost+
      (buildBuckets components.val.part id (List.finRange parts.components.size)).cost := by
    simp only [buildStoredNumericGlobalTerminals,Comp.cost,List.length_append]
    rfl
  rw [hcost,Nat.cast_add,Nat.cast_add]
  have heR : (edges.cost : ℝ)≤35*prep.special.size := by exact_mod_cast heN
  have hlR : (edges.val.length : ℝ)≤prep.special.size := by exact_mod_cast hlen
  have hbR : ((buildBuckets components.val.part id (List.finRange parts.components.size)).cost : ℝ)≤5*prep.special.size := by exact_mod_cast hbucket
  nlinarith

end SSSP.Outer
