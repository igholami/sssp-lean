import SSSP.Routing.PivotGraph
import SSSP.Primitives.RetainedScalarArray

/-! Actual routing input: endpoint and weight scalar columns share a caller's
bounded arena and complete live inventory. The PivotGraph is an erased semantic
index; runtime routines use the retained counts and the charged column getters.
The descriptor is an inline register bundle, not one arbitrarily large cell. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedPivotInput (capacity : ℕ) (G : PivotGraph) (live : List (ScalarSpan capacity)) where
  arena : ScalarArena capacity
  vertices : ℕ
  vertices_eq : vertices=G.t
  edges : ℕ
  edges_eq : edges=G.M
  source : RetainedScalarArray capacity (Fin G.t) G.M
  target : RetainedScalarArray capacity (Fin G.t) G.M
  weight : RetainedScalarArray capacity ℝ G.M
  sourceOwned : ScalarArrayOwnership live source
  targetOwned : ScalarArrayOwnership live target
  weightOwned : ScalarArrayOwnership live weight
  bounded : ∀span∈live,span.limit≤arena.cursor
  disjoint : live.Pairwise ScalarSpan.Disjoint
  source_eq : ∀e : Fin G.M,source.cells[e.val]'(by rw [source.size_eq];exact e.isLt)=G.u e
  target_eq : ∀e : Fin G.M,target.cells[e.val]'(by rw [target.size_eq];exact e.isLt)=G.v e
  weight_eq : ∀e : Fin G.M,weight.cells[e.val]'(by rw [weight.size_eq];exact e.isLt)=G.a e

namespace RetainedPivotInput
variable {capacity : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}

/-- Allocation extends the complete inventory without recreating or forgetting
any input column. The returned allocation's cursor is the next runtime state. -/
def extend {α : Type} {n : ℕ} (input : RetainedPivotInput capacity G live)
    (allocation : RetainedScalarAllocation α n input.arena live) :
    RetainedPivotInput capacity G (allocation.table.span::live) where
  arena:=allocation.after
  vertices:=input.vertices
  vertices_eq:=input.vertices_eq
  edges:=input.edges
  edges_eq:=input.edges_eq
  source:=input.source
  target:=input.target
  weight:=input.weight
  sourceOwned:=allocation.preserveOwnership input.source input.sourceOwned
  targetOwned:=allocation.preserveOwnership input.target input.targetOwned
  weightOwned:=allocation.preserveOwnership input.weight input.weightOwned
  bounded:=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact le_of_eq allocation.cursor_eq.symm
    · have prior:=allocation.old_before span old
      have payload:=allocation.table.span.payload_eq
      have limit:=allocation.table.span.limit_eq
      rw [allocation.cursor_eq]
      omega
  disjoint:=allocation.owned.2
  source_eq:=input.source_eq
  target_eq:=input.target_eq
  weight_eq:=input.weight_eq

def readSource (input : RetainedPivotInput capacity G live) (e : Fin G.M) : Comp (Fin G.t) :=
  readRetainedScalar input.source input.sourceOwned e

def readTarget (input : RetainedPivotInput capacity G live) (e : Fin G.M) : Comp (Fin G.t) :=
  readRetainedScalar input.target input.targetOwned e

def readWeight (input : RetainedPivotInput capacity G live) (e : Fin G.M) : Comp ℝ :=
  readRetainedScalar input.weight input.weightOwned e

@[simp] theorem readSource_val (input : RetainedPivotInput capacity G live) (e : Fin G.M) :
    (input.readSource e).val=G.u e :=(readRetainedScalar_val _ _ _).trans (input.source_eq e)
@[simp] theorem readTarget_val (input : RetainedPivotInput capacity G live) (e : Fin G.M) :
    (input.readTarget e).val=G.v e :=(readRetainedScalar_val _ _ _).trans (input.target_eq e)
@[simp] theorem readWeight_val (input : RetainedPivotInput capacity G live) (e : Fin G.M) :
    (input.readWeight e).val=G.a e :=(readRetainedScalar_val _ _ _).trans (input.weight_eq e)

@[simp] theorem readSource_cost (input : RetainedPivotInput capacity G live) (e : Fin G.M) :
    (input.readSource e).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readTarget_cost (input : RetainedPivotInput capacity G live) (e : Fin G.M) :
    (input.readTarget e).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readWeight_cost (input : RetainedPivotInput capacity G live) (e : Fin G.M) :
    (input.readWeight e).cost=4 :=readRetainedScalar_cost _ _ _

/-- Reframe existing input columns using an actual returned arena cursor and
an extended live inventory. No column is copied or reconstructed. -/
def withInventory (input : RetainedPivotInput capacity G live)
    (after : ScalarArena capacity) (newLive : List (ScalarSpan capacity))
    (contains : ∀span∈live,span∈newLive) (bounded : ∀span∈newLive,span.limit≤after.cursor)
    (disjoint : newLive.Pairwise ScalarSpan.Disjoint) : RetainedPivotInput capacity G newLive where
  arena:=after
  vertices:=input.vertices
  vertices_eq:=input.vertices_eq
  edges:=input.edges
  edges_eq:=input.edges_eq
  source:=input.source
  target:=input.target
  weight:=input.weight
  sourceOwned:=⟨contains _ input.sourceOwned.1,disjoint⟩
  targetOwned:=⟨contains _ input.targetOwned.1,disjoint⟩
  weightOwned:=⟨contains _ input.weightOwned.1,disjoint⟩
  bounded:=bounded
  disjoint:=disjoint
  source_eq:=input.source_eq
  target_eq:=input.target_eq
  weight_eq:=input.weight_eq

/-- Input-layout word-width certificate. This concerns represented input
words and physical addresses, not an assumed operation count. Producers must
derive it from their physical input size and chosen global machine width. -/
structure WordWidth (input : RetainedPivotInput capacity G live) (W : ℕ) : Prop where
  vertices : input.vertices<2^W
  edges : input.edges<2^W
  addresses : capacity<2^W

theorem readSource_word_bound (input : RetainedPivotInput capacity G live) (W : ℕ)
    (width : input.WordWidth W) (e : Fin G.M) : (input.readSource e).val.val<2^W :=by
  have vertex:=width.vertices
  rw [input.vertices_eq] at vertex
  exact lt_trans (input.readSource e).val.isLt vertex

theorem readTarget_word_bound (input : RetainedPivotInput capacity G live) (W : ℕ)
    (width : input.WordWidth W) (e : Fin G.M) : (input.readTarget e).val.val<2^W :=by
  have vertex:=width.vertices
  rw [input.vertices_eq] at vertex
  exact lt_trans (input.readTarget e).val.isLt vertex

theorem originalID_word_bound (input : RetainedPivotInput capacity G live) (W : ℕ)
    (width : input.WordWidth W) (e : Fin G.M) : e.val<2^W :=by
  have edge:=width.edges
  rw [input.edges_eq] at edge
  exact lt_trans e.isLt edge

end RetainedPivotInput
end SSSP.Routing
