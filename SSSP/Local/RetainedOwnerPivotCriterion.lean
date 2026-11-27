import SSSP.Local.RetainedOwnerSteinerDegreesSemantics
import SSSP.Local.RetainedOwnerActiveParentSemantics
import SSSP.Local.RetainedOwnerPivotFlagRunSemantics
import SSSP.Local.OwnerSteinerDegree

/-! Connect actual count/degree/flag outputs to the paper's pivot set A.
The semantic input invariants are discharged by the preceding executed stages. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem buildSteinerDegrees_pivot_test (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (initial : State input) (b : ℕ) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity)
    (markSpec : ∀u,initial.markedValue u=true ↔u∈markSetA0 G T b)
    (counts : ∀u,initial.pendingValue u=markedSubtreeCount (rootedOfTree T root) initial.markedValue u) (v : Fin G.n) :
    ((buildSteinerDegrees input initial space).val.state.values.markedValue v=true ∨
      3≤(buildSteinerDegrees input initial space).val.state.degreeValue v) ↔v∈pivotSetA G T b :=by
  have spec:=buildSteinerDegrees_spec input initial space
  have marker:=congrArg (fun table : RetainedScalarArray capacity Bool G.n=>
    table.cells[v.val]'(by rw [table.size_eq];exact v.isLt)) spec.2.1
  change (buildSteinerDegrees input initial space).val.state.values.markedValue v=initial.markedValue v at marker
  have totalEq : (buildSteinerDegrees input initial space).val.totalMarks=
      markedSubtreeCount (rootedOfTree T root) initial.markedValue root :=by
    rw [buildSteinerDegrees_total,readRetainedScalar_val]
    change initial.pendingValue input.rootWord=_
    rw [input.rootWord_eq]
    exact counts root
  have activeSpec:=ActiveParent_iff_steiner input initial b
    (buildSteinerDegrees input initial space).val.totalMarks initial.markedValue markSpec counts totalEq
  have paper:=parentDegree_sum_pivot_iff T root b
    (ActiveParent input initial (buildSteinerDegrees input initial space).val.totalMarks) activeSpec v
  rw [marker,markSpec v,spec.2.2 v]
  simpa only [degreeContribution] using paper

 theorem buildPivotFlags_correct (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (initial : State input) (b : ℕ) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity)
    (markSpec : ∀u,initial.markedValue u=true ↔u∈markSetA0 G T b)
    (counts : ∀u,initial.pendingValue u=markedSubtreeCount (rootedOfTree T root) initial.markedValue u) (v : Fin G.n) :
    (buildPivotFlags (buildSteinerDegrees input initial space).val.frame
      (buildSteinerDegrees input initial space).val.state).val.values.markedValue v=true ↔v∈pivotSetA G T b :=by
  rw [(buildPivotFlags_spec _ _).2.2 v,pivotFlagValue_true]
  exact buildSteinerDegrees_pivot_test input initial b space markSpec counts v

end SSSP.Local.RetainedOwnerResidual
