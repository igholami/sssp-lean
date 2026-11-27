import SSSP.Local.RuntimeLocalPairSemantics
import SSSP.Local.RuntimeLocalForestCertificateCore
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

theorem pairSemantics (hmst : T.IsMST) :
 PairBottleneckSemantics graph.graph out.joined.expansion.result.forest out.joined.expansion.result.height
  (out.graphLeaf graph) :=
 out.pairSemanticsOfReal graph
   (out.joined.realThresholdPairSemantics hmst out.lowerBound
    out.source.source.source.radial.owners.assignment.cutList out.cuts_complete out.originals)

theorem forestCertificate (hmst : T.IsMST) :
 ForestHierarchyCertificate graph.graph out.joined.expansion.result.forest out.joined.expansion.result.height
  (out.graphLeaf graph) :=
 out.forestCertificateOfPairs graph hmst
   (out.joined.realThresholdPairSemantics hmst out.lowerBound
    out.source.source.source.radial.owners.assignment.cutList out.cuts_complete out.originals)
end RuntimeLocalForestPipeline
end SSSP.Local
