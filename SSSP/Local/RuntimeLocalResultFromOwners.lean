import SSSP.Local.RuntimeLocalForestFromOwners
import SSSP.Local.RuntimeLocalHierarchyResult
import SSSP.Local.RuntimeLocalLinkCount

/-! Public result assembly consumes the supplied owner arrays and every
returned forest, packed state graph, native-entry and hierarchy stage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalResultInputFromOwners"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalHierarchyResultFromOwners"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalForestPipelineFromOwners_arcs_le"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalResultInputFromOwners_cost"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalResultInputFromOwners_arcs_le"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalHierarchyResultFromOwners_links_length"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
 (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
 (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
 (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
 (hcutsComplete : ∀e,e∈owners.assignment.cutList ↔e∈owners.decomp.cutEdges)

theorem buildRuntimeLocalForestPipelineFromOwners_arcs_le :
 (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).val.source.source.source.computed.prepared.arcs.length≤
 8*(reducedGraph G T).m+2*G.n := by
 let radial:=buildStoredLocalRadialCacheFromOwners owners howner hpivots
 let P:=localRadialParams G T radial.val.owners.decomp
 have h:=enumerateStoredStateArcs_length_tight P radial.val.cache.tables
 change (enumerateStoredStateArcs P radial.val.cache.tables).val.val.length≤
  8*(reducedGraph G T).m+2*G.n
 exact h

noncomputable def buildRuntimeLocalResultInputFromOwners : Comp (RuntimeLocalResultInput G T hlarge) :=
 let source:=buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete
 let P:=localRadialParams G T source.val.source.source.source.radial.owners.decomp
 let graph:=buildRuntimeStateGraph P source.val.source.source.source.computed.prepared
 let entry:=buildRuntimeNativeEntries P source.val.source.source.source.computed.prepared.packing
 { val:=⟨source.val,graph.val,entry.val.val,entry.val.property,fun _=>rfl⟩
   trace:=source.trace++graph.trace++entry.trace }

attribute [local irreducible] buildRuntimeLocalForestPipelineFromOwners buildRuntimeStateGraph buildRuntimeNativeEntries

theorem buildRuntimeLocalResultInputFromOwners_cost :
 (buildRuntimeLocalResultInputFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).cost≤
 (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost+
 152*(reducedGraph G T).m+47*G.n := by
 let source:=buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete
 let P:=localRadialParams G T source.val.source.source.source.radial.owners.decomp
 let input:=source.val.source.source.source.computed.prepared
 have hg:=buildRuntimeStateGraph_cost P input
 have hn : input.packing.arrays.inverse.size≤4*G.n := input.packed_size_le
 have he:=buildRuntimeLocalForestPipelineFromOwners_arcs_le G T owners howner hpivots hmst hlarge hcutsComplete
 change input.arcs.length≤8*(reducedGraph G T).m+2*G.n at he
 have hentry:=buildRuntimeNativeEntries_cost P input.packing
 change (buildRuntimeNativeEntries P input.packing).cost=5*G.n at hentry
 have hc : (buildRuntimeLocalResultInputFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).cost=
  source.cost+(buildRuntimeStateGraph P input).cost+(buildRuntimeNativeEntries P input.packing).cost := by
  simp only [buildRuntimeLocalResultInputFromOwners,Comp.cost,List.length_append]
  rfl
 rw [hc]
 dsimp only [source] at hg hn he hentry ⊢
 omega

theorem buildRuntimeLocalResultInputFromOwners_arcs_le :
 (buildRuntimeLocalResultInputFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).val.graph.graph.M≤
 8*(reducedGraph G T).m+2*G.n := by
 rw [(buildRuntimeLocalResultInputFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).val.graph.m_eq]
 exact buildRuntimeLocalForestPipelineFromOwners_arcs_le G T owners howner hpivots hmst hlarge hcutsComplete

noncomputable def buildRuntimeLocalHierarchyResultFromOwners : Comp (LocalHierarchyResult G) := by
 let input:=buildRuntimeLocalResultInputFromOwners G T owners howner hpivots hmst hlarge hcutsComplete
 have hm : (reducedGraph G T).m≤G.m := by
  change (reducedEdgeList G T).length≤G.m
  exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=G.m))
 have harcs:=buildRuntimeLocalResultInputFromOwners_arcs_le G T owners howner hpivots hmst hlarge hcutsComplete
 have hbound : input.val.graph.graph.M≤8*G.m+2*G.n := by
  change input.val.graph.graph.M≤_ at harcs
  omega
 exact assembleRuntimeLocalHierarchyResult G T hmst hlarge input hbound

theorem buildRuntimeLocalHierarchyResultFromOwners_links_length :
 (buildRuntimeLocalHierarchyResultFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).val.H.links.length=
 (buildRuntimeLocalHierarchyResultFromOwners G T owners howner hpivots hmst hlarge hcutsComplete).val.D.M := by
 unfold buildRuntimeLocalHierarchyResultFromOwners
 exact assembleRuntimeLocalHierarchyResult_links_length _ _ _ _ _ _
end SSSP.Local
