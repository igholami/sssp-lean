import SSSP.Primitives.RetainedIncidenceReaders
import SSSP.Primitives.ReadonlyGraphBucketExtension

/-! Actual linked incidence columns for an input graph. Every original edge
has two handles, including loops; consumers may inspect each endpoint in at
most two visits per edge. The already checked bucket builder does the writes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def retainedIncidenceKey {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (nodes : ℕ) (nodeEq : nodes=G.n) (countEq : count=2*G.m) (handle : Fin count) : Comp (Fin nodes) :=
  Comp.map (Fin.cast nodeEq.symm) (readRetainedIncidenceSource input countEq handle)

theorem retainedIncidenceKey_cost {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (nodes : ℕ) (nodeEq : nodes=G.n) (countEq : count=2*G.m) (handle : Fin count) :
    (retainedIncidenceKey input nodes nodeEq countEq handle).cost=8 :=by
  change (readRetainedIncidenceSource input countEq handle).cost=8
  exact readRetainedIncidenceSource_cost input countEq handle

structure RetainedIncidences {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live) where
  after : ScalarArena capacity
  nodeCountWord : ℕ
  nodeCount_eq : nodeCountWord=G.n
  handleCountWord : ℕ
  handleCount_eq : handleCountWord=2*G.m
  heads : RetainedScalarArray capacity ℕ nodeCountWord
  next : RetainedScalarArray capacity ℕ handleCountWord
  heads_owned : ScalarArrayOwnership (next.span::heads.span::live) heads
  next_owned : ScalarArrayOwnership (next.span::heads.span::live) next
  separate : heads.span.Disjoint next.span
  head_le : ∀i : Fin nodeCountWord,heads.cells[i.val]'(by rw [heads.size_eq];exact i.isLt)≤handleCountWord
  next_le : ∀i : Fin handleCountWord,next.cells[i.val]'(by rw [next.size_eq];exact i.isLt)≤handleCountWord
  advances : ∀i : Fin handleCountWord,i.val<next.cells[i.val]'(by rw [next.size_eq];exact i.isLt)
  cursor_eq : after.cursor=input.arena.cursor+3+nodeCountWord+3+handleCountWord
  bounded : ∀span∈next.span::heads.span::live,span.limit≤after.cursor

@[inline] def RetainedIncidences.buckets {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G live}
    (incidences : RetainedIncidences input) :
    RetainedHandleBuckets capacity incidences.handleCountWord incidences.nodeCountWord
      (incidences.next.span::incidences.heads.span::live) where
  heads:=incidences.heads
  next:=incidences.next
  heads_owned:=incidences.heads_owned
  next_owned:=incidences.next_owned
  separate:=incidences.separate
  head_le:=incidences.head_le
  next_le:=incidences.next_le
  advances:=incidences.advances

noncomputable def buildRetainedIncidences {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (space : input.arena.cursor+3+G.n+3+2*G.m≤capacity) : Comp (RetainedIncidences input) :=by
  let nodes:=input.readNodeCount
  let edges:=input.readEdgeCount
  let count:=Comp.wordAdd edges.val edges.val
  have nodeEq : nodes.val=G.n :=input.readNodeCount_val
  have countEq : count.val=2*G.m :=by simp only [count,Comp.wordAdd_val,edges,input.readEdgeCount_val,two_mul]
  let allocateCall:=Comp.emit .call ()
  let allocation:=allocateRetainedBuckets count.val nodes.val input.arena live input.bounded input.disjoint
    (by rw [nodeEq,countEq];exact space)
  let borrowed:=input.extendBuckets allocation.val
  let reader:=retainedIncidenceKey borrowed nodes.val nodeEq countEq
  let buildCall:=Comp.emit .call ()
  let built:=RetainedHandleBuckets.build reader count.val (le_refl _) allocation.val.buckets allocation.val.headsAbove
  have spans:=RetainedHandleBuckets.build_spans reader count.val (le_refl _) allocation.val.buckets allocation.val.headsAbove
  have inventory : built.val.next.span::built.val.heads.span::live=
      allocation.val.next.span::allocation.val.heads.span::live :=by rw [spans.1,spans.2];rfl
  let result : RetainedIncidences input := {
    after:=allocation.val.after
    nodeCountWord:=nodes.val
    nodeCount_eq:=nodeEq
    handleCountWord:=count.val
    handleCount_eq:=countEq
    heads:=built.val.heads
    next:=built.val.next
    heads_owned:=by rw [inventory];exact built.val.heads_owned
    next_owned:=by rw [inventory];exact built.val.next_owned
    separate:=built.val.separate
    head_le:=built.val.head_le
    next_le:=built.val.next_le
    advances:=built.val.advances
    cursor_eq:=allocation.val.cursor_eq
    bounded:=by rw [inventory];exact allocation.val.bounded }
  exact ⟨result,nodes.trace++edges.trace++count.trace++allocateCall.trace++allocation.trace++buildCall.trace++built.trace⟩
end SSSP.Primitives
