import SSSP.Local.RuntimeLocalResultInput
import SSSP.Local.RuntimeLocalForestFromReduced

/-! Retain the returned reduction as the actual input to the public local graph. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
-- Optional premise indexing is unnecessary for these dependent pipeline wrappers.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalResultInputFromReduced"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalResultInputFromReduced_eq"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical

noncomputable def buildRuntimeLocalResultInputFromReduced (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) : Comp (RuntimeLocalResultInput G T hlarge) :=
  let source := buildRuntimeLocalForestPipelineFromReduced G T hmst hlarge reduced hreduced
  let P := localRadialParams G T source.val.source.source.source.radial.owners.decomp
  let graph := buildRuntimeStateGraph P source.val.source.source.source.computed.prepared
  let entry := buildRuntimeNativeEntries P source.val.source.source.source.computed.prepared.packing
  { val := ⟨source.val,graph.val,entry.val.val,entry.val.property,fun _ =>rfl⟩
    trace := source.trace++graph.trace++entry.trace }

theorem buildRuntimeLocalResultInputFromReduced_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) :
    buildRuntimeLocalResultInputFromReduced G T hmst hlarge reduced hreduced=
      buildRuntimeLocalResultInput G T hmst hlarge := by
  subst reduced
  rfl
end SSSP.Local
