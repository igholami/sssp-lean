import SSSP.Local.RuntimeLocalResultFromReduced
import SSSP.Local.RuntimeLocalForestCertificate
import SSSP.Local.RuntimeOriginalForestCertificate
import SSSP.Local.LocalSmallBranch

/-! Build the public local result from the retained numeric forest and graph,
including the executed hierarchy flags, queries, rank table and physical links. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RuntimeLocalResultInput"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "assembleRuntimeLocalHierarchyResult"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalHierarchyResult"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical

namespace RuntimeLocalResultInput
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {hlarge : 2*(L G.n)^4< G.n}
  (input : RuntimeLocalResultInput G T hlarge)

/-- A view of the actual retained terminal array with the identical numeric state ID. -/
def numericLeaf (s : Fin input.graph.graph.N) : Fin input.source.joined.expansion.result.size :=
  input.source.joined.expansion.result.terminalLeaf (Fin.cast input.graph.n_eq s)

theorem graphLeaf_eq_numeric : input.source.graphLeaf input.graph=input.numericLeaf := by
  funext s
  change input.source.joined.expansion.result.terminalLeaf
    (input.source.source.source.source.computed.prepared.packing.index (input.graph.stateIndex.symm s))=_
  exact congrArg input.source.joined.expansion.result.terminalLeaf
    ((congrArg input.source.source.source.source.computed.prepared.packing.index
      (input.graphStateIndex_eq s)).trans
        (input.source.source.source.source.computed.prepared.packing.index.apply_symm_apply _))

theorem numericForestCertificate (hmst : T.IsMST) :
    ForestHierarchyCertificate (reducedStateGraphToOriginal G T input.graph.graph)
      input.source.joined.expansion.result.forest input.source.joined.expansion.result.height input.numericLeaf := by
  have hc := (input.source.forestCertificate input.graph hmst).toOriginal
  exact hc.congrLeaf input.graphLeaf_eq_numeric
end RuntimeLocalResultInput


noncomputable def assembleRuntimeLocalHierarchyResult (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n)
    (input : Comp (RuntimeLocalResultInput G T hlarge))
    (harcs : input.val.graph.graph.M≤8*G.m+2*G.n) : Comp (LocalHierarchyResult G) := by
  let graph := input.val.graph
  let source := input.val.source
  let original := reducedStateGraphToOriginal G T graph.graph
  let certificate := input.val.numericForestCertificate hmst
  let hierarchy := buildOrderedHierarchyFromForest original source.joined.expansion.result.forest
    source.joined.expansion.result.height input.val.numericLeaf certificate
  exact {
    val := {
      D := original
      N_le := graph.states_le
      copies_per_vertex_le := graph.copies_le
      M_le := harcs
      H := hierarchy.val
      c0_eq := buildOrderedHierarchyFromForest_c0 _ _ _ _ certificate
      isAnc_root := buildOrderedHierarchyFromForest_isAnc_root _ _ _ _ certificate
      nativeEntry := input.val.nativeEntry
      nativeEntry_proj := by
        intro v
        exact (congrArg original.proj (input.val.nativeEntry_eq v)).trans (graph.proj_eq _)
      geodesic_realized := by
        intro s t walk hgeo
        exact Eq.mpr (congrArg
          (fun start : Fin original.N =>∃x,original.proj x=t ∧∃q : original.Walk start x,q.len=walk.len)
          (input.val.nativeEntry_eq s))
          (runtimeOriginal_geodesic G T source.source.source.source.radial.owners.decomp
            graph hmst hlarge s t walk hgeo)
    }
    trace := input.trace++hierarchy.trace }


noncomputable def buildRuntimeLocalHierarchyResult (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n) : Comp (LocalHierarchyResult G) := by
  let input := buildRuntimeLocalResultInput G T hmst hlarge
  have hm : (reducedGraph G T).m≤ G.m := by
    change (reducedEdgeList G T).length≤ G.m
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := G.m))
  have harcs := buildRuntimeLocalResultInput_arcs_le G T hmst hlarge
  have hbound : input.val.graph.graph.M≤8*G.m+2*G.n := by
    change input.val.graph.graph.M≤ _ at harcs
    omega
  exact assembleRuntimeLocalHierarchyResult G T hmst hlarge input hbound


attribute [local irreducible] assembleRuntimeLocalHierarchyResult buildOrderedHierarchyFromForest
  buildRuntimeLocalResultInput buildRuntimeLocalForestPipeline

theorem assembleRuntimeLocalHierarchyResult_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n)
    (input : Comp (RuntimeLocalResultInput G T hlarge))
    (harcs : input.val.graph.graph.M≤8*G.m+2*G.n) :
    (assembleRuntimeLocalHierarchyResult G T hmst hlarge input harcs).cost≤
      input.cost+70000*(input.val.graph.graph.N+input.val.graph.graph.M+1) := by
  let source := input.val.source
  let graph := input.val.graph
  let original := reducedStateGraphToOriginal G T graph.graph
  let certificate := input.val.numericForestCertificate hmst
  let hierarchy := buildOrderedHierarchyFromForest original source.joined.expansion.result.forest
    source.joined.expansion.result.height input.val.numericLeaf certificate
  have hc := buildOrderedHierarchyFromForest_cost_le original source.joined.expansion.result.forest
    source.joined.expansion.result.height input.val.numericLeaf certificate
  change hierarchy.cost≤ _ at hc
  have he : (assembleRuntimeLocalHierarchyResult G T hmst hlarge input harcs).cost=input.cost+hierarchy.cost := by
    unfold assembleRuntimeLocalHierarchyResult
    simp only [Comp.cost,List.length_append]
    rfl
  rw [he]
  exact Nat.add_le_add_left hc input.cost

theorem buildRuntimeLocalHierarchyResult_cost_sharp (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n) :
    ((buildRuntimeLocalHierarchyResult G T hmst hlarge).cost : ℝ)≤
      603000*(G.m : ℝ)+1350000*(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4))) := by
  let input := buildRuntimeLocalResultInput G T hmst hlarge
  have hM := buildRuntimeLocalResultInput_arcs_le G T hmst hlarge
  change input.val.graph.graph.M≤8*(reducedGraph G T).m+2*G.n at hM
  have hm : (reducedGraph G T).m≤ G.m := by
    change (reducedEdgeList G T).length≤ G.m
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := G.m))
  have hbound : input.val.graph.graph.M≤8*G.m+2*G.n := by omega
  have hc := assembleRuntimeLocalHierarchyResult_cost G T hmst hlarge input hbound
  change (buildRuntimeLocalHierarchyResult G T hmst hlarge).cost≤ _ at hc
  have hN := input.val.graph.states_le
  have hnat : (buildRuntimeLocalHierarchyResult G T hmst hlarge).cost≤ input.cost+
      560000*(reducedGraph G T).m+490000*G.n := by
    change input.val.graph.graph.N≤4*G.n at hN
    have hn := G.n_pos
    omega
  have hcR : ((buildRuntimeLocalHierarchyResult G T hmst hlarge).cost : ℝ)≤(input.cost : ℝ)+
      560000*((reducedGraph G T).m : ℝ)+490000*(G.n : ℝ) := by exact_mod_cast hnat
  have hi := buildRuntimeLocalResultInput_cost G T hmst hlarge
  have hiR : (input.cost : ℝ)≤((buildRuntimeLocalForestPipeline G T hmst hlarge).cost : ℝ)+
      152*((reducedGraph G T).m : ℝ)+47*(G.n : ℝ) := by exact_mod_cast hi
  have hf := buildRuntimeLocalForestPipeline_cost_sharp G T hmst hlarge
  have hmR : ((reducedGraph G T).m : ℝ)≤(G.m : ℝ) := by exact_mod_cast hm
  have hnll := mul_le_mul_of_nonneg_left (one_add_loglog_ge_two G.n) (Nat.cast_nonneg G.n : (0 : ℝ)≤ _)
  generalize hresultCost : (buildRuntimeLocalHierarchyResult G T hmst hlarge).cost = resultCost at hcR ⊢
  generalize hinputCost : input.cost = inputCost at hcR hiR
  generalize hforestCost : (buildRuntimeLocalForestPipeline G T hmst hlarge).cost = forestCost at hiR hf
  nlinarith only [hcR,hiR,hf,hmR,hnll,(Nat.cast_nonneg G.m : (0 : ℝ)≤ _)]

noncomputable def buildRuntimeLocalHierarchyResultFromReduced (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n)
    (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) : Comp (LocalHierarchyResult G) := by
  let input := buildRuntimeLocalResultInputFromReduced G T hmst hlarge reduced hreduced
  have hm : (reducedGraph G T).m≤ G.m := by
    change (reducedEdgeList G T).length≤ G.m
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := G.m))
  have harcs : input.val.graph.graph.M≤8*(reducedGraph G T).m+2*G.n := by
    dsimp only [input]
    rw [buildRuntimeLocalResultInputFromReduced_eq]
    exact buildRuntimeLocalResultInput_arcs_le G T hmst hlarge
  have hbound : input.val.graph.graph.M≤8*G.m+2*G.n := by omega
  exact assembleRuntimeLocalHierarchyResult G T hmst hlarge input hbound

theorem buildRuntimeLocalHierarchyResultFromReduced_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n)
    (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) :
    buildRuntimeLocalHierarchyResultFromReduced G T hmst hlarge reduced hreduced=
      buildRuntimeLocalHierarchyResult G T hmst hlarge := by
  subst reduced
  unfold buildRuntimeLocalHierarchyResultFromReduced buildRuntimeLocalHierarchyResult
  simp only [buildRuntimeLocalResultInputFromReduced_eq]


end SSSP.Local
