import SSSP.Local.RealThresholdPairSemantics
import SSSP.Local.RuntimeLocalForestPipeline
import SSSP.Local.RuntimeLocalGlobalHeightOrder
import SSSP.Local.RuntimeStateGraphThresholds
import SSSP.Primitives.TerminalPrunedNodeWitness

/-! Complete hierarchy certificate for the executed local forest and executed
state graph. Runtime IDs are related solely through the retained state packing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
-- Deep production signatures are not indexed by optional premise suggestions.
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RuntimeLocalForestPipeline"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer SSSP.Evaluation RadialParams
open scoped Classical
namespace RuntimeLocalForestPipeline
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {hlarge : 2*(L G.n)^4<G.n}
 (out : RuntimeLocalForestPipeline G T hlarge)
 (graph : ConstructedRuntimeStateGraph (localRadialParams G T out.source.source.source.radial.owners.decomp)
   out.source.source.source.computed.prepared)

abbrev graphStateIndex : Fin graph.graph.N≃Fin out.source.source.source.computed.prepared.packing.arrays.inverse.size :=
 graph.stateIndex.symm.trans out.source.source.source.computed.prepared.packing.index

abbrev graphLeaf : Fin graph.graph.N→Fin out.joined.expansion.result.size :=
 fun s =>out.joined.expansion.result.terminalLeaf (out.graphStateIndex graph s)

abbrev pairSemanticsSpec :=
 RealThresholdPairSemantics out.joined.expansion.result.forest out.joined.expansion.result.height
  out.joined.expansion.result.terminalLeaf
  (fun P s t =>DirThresholdSCC G T out.source.source.source.radial.owners.decomp P
   (out.source.source.source.computed.prepared.packing.index.symm s)
   (out.source.source.source.computed.prepared.packing.index.symm t))

theorem pairSemanticsOfReal (spec : out.pairSemanticsSpec) :
 PairBottleneckSemantics graph.graph out.joined.expansion.result.forest out.joined.expansion.result.height
  (out.graphLeaf graph) := by
 apply spec.toStateGraph graph.graph (out.graphStateIndex graph)
 intro P h0 hdown s t
 have hh := runtimeStateGraph_scc_iff G T out.source.source.source.radial.owners.decomp graph P h0 hdown
   (graph.stateIndex.symm s) (graph.stateIndex.symm t)
 simpa only [graphStateIndex,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using hh

theorem forestCertificateOfPairs (hmst : T.IsMST) (semantics : out.pairSemanticsSpec) :
 ForestHierarchyCertificate graph.graph out.joined.expansion.result.forest out.joined.expansion.result.height
  (out.graphLeaf graph) := by
 apply hierarchyCertificateOfReindexedPairs out.joined.expansion.result.forest out.joined.expansion.result.height
   out.joined.expansion.result.terminalLeaf graph.graph (out.graphStateIndex graph) _ semantics
 · intro P h0 hdown s t
   have hh := runtimeStateGraph_scc_iff G T out.source.source.source.radial.owners.decomp graph P h0 hdown
     (graph.stateIndex.symm s) (graph.stateIndex.symm t)
   simpa only [graphStateIndex,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using hh
 · exact out.joined.terminal_injective
 · exact out.joined.terminal_leaf
 · exact out.joined.terminal_descendant
 · exact out.joined.terminal_height_zero
 · exact out.joined.height_parent_strict hmst out.lowerBound out.source.source.source.radial.owners.assignment.cutList
     (fun e he =>(out.cuts_complete e).mp he) out.originals
 · exact out.joined.parent_positive
 · exact out.joined.internal_height_positive
 · exact out.joined.expansion.result.nonterminal_lca_witness
 · exact out.joined.nonterminal_children
end RuntimeLocalForestPipeline
end SSSP.Local
