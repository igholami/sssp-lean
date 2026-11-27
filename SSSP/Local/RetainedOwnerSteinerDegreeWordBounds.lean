import SSSP.Local.RetainedOwnerSteinerDegreesSemantics
import SSSP.Local.OwnerActiveParentNeighbors

/-! Degree words remain bounded by the vertex count. This follows from the
actual endpoint-sum semantics and rooted-tree adjacency, not a word-size or
operation-count assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem runSteinerDegrees_nondecreasing (input : RetainedMSTSelectionInput G T root capacity live)
    (totalMarks remaining : ℕ) (bound : remaining ≤ input.graph.nWord) (state : DegreeState input) (v : Fin G.n) :
    state.degreeValue v≤(runSteinerDegrees input totalMarks remaining bound state).val.degreeValue v :=by
  have h:=(runSteinerDegrees_spec input totalMarks remaining bound state).2 v
  omega

 theorem buildSteinerDegrees_word_bound (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) (v : Fin G.n) :
    (buildSteinerDegrees input initial space).val.state.degreeValue v≤ input.graph.nWord :=by
  rw [(buildSteinerDegrees_spec input initial space).2.2 v]
  have h:=parentDegree_sum_le_nodes (rootedOfTree T root)
    (ActiveParent input initial (buildSteinerDegrees input initial space).val.totalMarks)
    (fun u enabled=>enabled.1) v
  conv_rhs=>rw [input.graph.nWord_eq]
  simpa only [degreeContribution] using h

end SSSP.Local.RetainedOwnerResidual
