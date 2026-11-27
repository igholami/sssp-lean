import SSSP.Primitives.RetainedScalarArray
import SSSP.Evaluation.Hierarchy

/-! Physical input of registered evaluation. Source, target and length are
three retained scalar columns with actual allocation provenance. `D` supplies
only erased correspondence/correctness statements; no executable accessor
calls a mathematical `D.src`, `D.dst`, or `D.len` callback.

The descriptor fields are an already loaded fixed register bundle. A caller
that obtains this bundle through a stored object handle must count that load.
-/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

structure RetainedStateGraph {phys : Multigraph} (D : StateGraph phys) (capacity : ℕ)
    (live : List (ScalarSpan capacity)) where
  arena : ScalarArena capacity
  nWord : ℕ
  mWord : ℕ
  nWord_eq : nWord=D.N
  mWord_eq : mWord=D.M
  node_bound : nWord≤capacity
  arc_bound : mWord≤capacity
  source : RetainedScalarArray capacity (Fin D.N) D.M
  target : RetainedScalarArray capacity (Fin D.N) D.M
  length : RetainedScalarArray capacity ℝ D.M
  source_owned : ScalarArrayOwnership live source
  target_owned : ScalarArrayOwnership live target
  length_owned : ScalarArrayOwnership live length
  bounded : ∀ span∈live,span.limit≤arena.cursor
  disjoint : live.Pairwise ScalarSpan.Disjoint
  columns_disjoint : [source.span,target.span,length.span].Pairwise ScalarSpan.Disjoint
  source_spec : ∀ e : Fin D.M,source.cells[e.val]'(by rw [source.size_eq];exact e.isLt)=D.src e
  target_spec : ∀ e : Fin D.M,target.cells[e.val]'(by rw [target.size_eq];exact e.isLt)=D.dst e
  length_spec : ∀ e : Fin D.M,length.cells[e.val]'(by rw [length.size_eq];exact e.isLt)=D.len e

namespace RetainedStateGraph

/-- Retain the same graph columns when a caller extends the live arena. No
span is rebound or released; the new cursor and permissions come from actual
caller allocation results. All data fields are existing register aliases. -/
@[inline] def extend {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live)
    (arena : ScalarArena capacity) (current : List (ScalarSpan capacity))
    (embedding : live⊆current) (bounded : ∀ span∈current,span.limit≤arena.cursor)
    (disjoint : current.Pairwise ScalarSpan.Disjoint) : RetainedStateGraph D capacity current := {
  arena := arena
  nWord := graph.nWord
  mWord := graph.mWord
  nWord_eq := graph.nWord_eq
  mWord_eq := graph.mWord_eq
  node_bound := graph.node_bound
  arc_bound := graph.arc_bound
  source := graph.source
  target := graph.target
  length := graph.length
  source_owned := ⟨embedding graph.source_owned.1,disjoint⟩
  target_owned := ⟨embedding graph.target_owned.1,disjoint⟩
  length_owned := ⟨embedding graph.length_owned.1,disjoint⟩
  bounded := bounded
  disjoint := disjoint
  columns_disjoint := graph.columns_disjoint
  source_spec := graph.source_spec
  target_spec := graph.target_spec
  length_spec := graph.length_spec }

@[inline] def readSource {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) : Comp (Fin D.N) :=
  readRetainedScalar graph.source graph.source_owned e

@[inline] def readTarget {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) : Comp (Fin D.N) :=
  readRetainedScalar graph.target graph.target_owned e

@[inline] def readLength {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) : Comp ℝ :=
  readRetainedScalar graph.length graph.length_owned e

@[simp] theorem readSource_val {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) :
    (graph.readSource e).val=D.src e := (readRetainedScalar_val _ _ _).trans (graph.source_spec e)

@[simp] theorem readTarget_val {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) :
    (graph.readTarget e).val=D.dst e := (readRetainedScalar_val _ _ _).trans (graph.target_spec e)

@[simp] theorem readLength_val {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) :
    (graph.readLength e).val=D.len e := (readRetainedScalar_val _ _ _).trans (graph.length_spec e)

@[simp] theorem readSource_cost {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) :
    (graph.readSource e).cost=4 := readRetainedScalar_cost _ _ _

@[simp] theorem readTarget_cost {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) :
    (graph.readTarget e).cost=4 := readRetainedScalar_cost _ _ _

@[simp] theorem readLength_cost {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (graph : RetainedStateGraph D capacity live) (e : Fin D.M) :
    (graph.readLength e).cost=4 := readRetainedScalar_cost _ _ _

end RetainedStateGraph
end SSSP.Evaluation
