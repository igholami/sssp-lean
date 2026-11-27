import SSSP.Local.RuntimeLocalResultFromOwners
import SSSP.Local.RuntimeLocalForestFromOwnersCost
/-! Sharp cost of the executed public result assembly. Supplied owner
construction is charged separately by its caller. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalHierarchyResultFromOwners_cost_sharp"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
 (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
 (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
 (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
 (hcutsComplete : ∀e,e∈owners.assignment.cutList ↔e∈owners.decomp.cutEdges)

attribute [local irreducible] assembleRuntimeLocalHierarchyResult buildOrderedHierarchyFromForest
 buildRuntimeLocalResultInputFromOwners buildRuntimeLocalForestPipelineFromOwners

theorem buildRuntimeLocalHierarchyResultFromOwners_cost_sharp :
    ((buildRuntimeLocalHierarchyResultFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).cost : ℝ)≤
      603000*(G.m : ℝ)+1350000*(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4))) := by
  let input := buildRuntimeLocalResultInputFromOwners G T owners howner hpivots hmst hlarge hcutsComplete
  have hM := buildRuntimeLocalResultInputFromOwners_arcs_le G T owners howner hpivots hmst hlarge hcutsComplete
  change input.val.graph.graph.M≤8*(reducedGraph G T).m+2*G.n at hM
  have hm : (reducedGraph G T).m≤ G.m := by
    change (reducedEdgeList G T).length≤ G.m
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := G.m))
  have hbound : input.val.graph.graph.M≤8*G.m+2*G.n := by omega
  have hc := assembleRuntimeLocalHierarchyResult_cost G T hmst hlarge input hbound
  change (buildRuntimeLocalHierarchyResultFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).cost≤ _ at hc
  have hN := input.val.graph.states_le
  have hnat : (buildRuntimeLocalHierarchyResultFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).cost≤ input.cost+
      560000*(reducedGraph G T).m+490000*G.n := by
    change input.val.graph.graph.N≤4*G.n at hN
    have hn := G.n_pos
    omega
  have hcR : ((buildRuntimeLocalHierarchyResultFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).cost : ℝ)≤(input.cost : ℝ)+
      560000*((reducedGraph G T).m : ℝ)+490000*(G.n : ℝ) := by exact_mod_cast hnat
  have hi := buildRuntimeLocalResultInputFromOwners_cost G T owners howner hpivots hmst hlarge hcutsComplete
  have hiR : (input.cost : ℝ)≤((buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost : ℝ)+
      152*((reducedGraph G T).m : ℝ)+47*(G.n : ℝ) := by exact_mod_cast hi
  have hf := buildRuntimeLocalForestPipelineFromOwners_cost_sharp G T owners howner hpivots hmst hlarge hcutsComplete
  have hmR : ((reducedGraph G T).m : ℝ)≤(G.m : ℝ) := by exact_mod_cast hm
  have hnll := mul_le_mul_of_nonneg_left (one_add_loglog_ge_two G.n) (Nat.cast_nonneg G.n : (0 : ℝ)≤ _)
  generalize hresultCost : (buildRuntimeLocalHierarchyResultFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).cost = resultCost at hcR ⊢
  generalize hinputCost : input.cost = inputCost at hcR hiR
  generalize hforestCost : (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost = forestCost at hiR hf
  nlinarith only [hcR,hiR,hf,hmR,hnll,(Nat.cast_nonneg G.m : (0 : ℝ)≤ _)]

end SSSP.Local
