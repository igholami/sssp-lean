import SSSP.Primitives.RetainedEulerLoop
import SSSP.Primitives.RetainedTraversalStackAllocation

/-! Allocate the output before private traversal scratch, then initialize the
actual root frame and first output word. Input child columns are borrowed from
the caller's current arena; only current table versions escape. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedEulerFrame {capacity n : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    (forest : RootedForest n) (children : RetainedChildLists parents childBefore childLive) (root : Fin n) where
  after : ScalarArena capacity
  checkpoint : ScalarCheckpoint capacity
  totalWord : ℕ
  total_eq : totalWord=2*n-1
  outputSpan : ScalarSpan capacity
  output_header : outputSpan.header=children.after.cursor
  nodeSpan : ScalarSpan capacity
  linkSpan : ScalarSpan capacity
  state : RetainedEulerState (total:=totalWord) forest children
    ((eulerSubtree forest root).map Fin.val)
    (linkSpan::nodeSpan::outputSpan::children.next.span::children.heads.span::childLive) outputSpan
  expected_length : ((eulerSubtree forest root).map Fin.val).length=totalWord
  height_eq : state.stack.height=1
  written_eq : state.output.written=1
  saved_eq : checkpoint.saved=outputSpan.limit
  cursor_eq : after.cursor=checkpoint.saved+3+n+3+n
  kept_bounded : ∀span∈outputSpan::children.next.span::children.heads.span::childLive,
    span.limit≤checkpoint.saved

noncomputable def initializeRetainedEuler {capacity : ℕ} (size : ℕ) {forest : RootedForest size}
    {parents : RetainedScalarArray capacity ℕ size} {childBefore : ScalarArena capacity}
    {childLive : List (ScalarSpan capacity)}
    (children : RetainedChildLists parents childBefore childLive) (root : Fin size)
    (rootDepth : forest.depth root=0) (allAncestor : ∀v,forest.IsAncestor root v)
    (childCorrect : ∀v : Fin size,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (space : children.after.cursor+3+(2*size-1)+3+size+3+size≤capacity) :
    Comp (RetainedEulerFrame forest children root) :=by
  let twice:=Comp.wordAdd size size
  let total:=Comp.wordSub twice.val 1
  have totalEq : total.val=2*size-1 :=by simp only [total,twice,Comp.wordAdd_val,Comp.wordSub_val,two_mul]
  let reserveCall:=Comp.emit .call ()
  let output:=reserveRetainedScalarPrefix .word 0 children.after
    (children.next.span::children.heads.span::childLive) children.bounded children.next_owned.2 total.val
    (by rw [totalEq];omega)
  have outputCursor : output.val.after.cursor=children.after.cursor+3+total.val :=by
    rw [output.val.cursor_eq,output.val.table.span.limit_eq,output.val.table.span.payload_eq,
      output.val.header_eq,output.val.table.span_length_eq]
  have outputBounded : ∀span∈output.val.table.span::children.next.span::children.heads.span::childLive,
      span.limit≤output.val.after.cursor :=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact output.val.cursor_eq.symm.le
    · have prior:=children.bounded span old;rw [outputCursor];omega
  let checkpoint:=checkpointScalarArena output.val.after
  let stackCall:=Comp.emit .call ()
  let stack:=allocateTraversalStack size output.val.after
    (output.val.table.span::children.next.span::children.heads.span::childLive)
    outputBounded output.val.owned.2 (by rw [outputCursor,totalEq];exact space)
  have outputOwned : ScalarPrefixOwnership
      (stack.val.links.span::stack.val.nodes.span::output.val.table.span::children.next.span::children.heads.span::childLive)
      output.val.table :=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),stack.val.links_owned.2⟩
  let head:=children.first root
  have stackRoom : stack.val.stack.height<size :=by
    change stack.val.nodes.written<size
    rw [stack.val.nodes_empty]
    have positive:=root.isLt
    omega
  let pushed:=stack.val.stack.push root head.val (children.first_le root) stackRoom
  have outputRoom : output.val.table.written<total.val :=by
    change 0<total.val
    rw [totalEq]
    have positive:=root.isLt
    omega
  let appended:=appendRetainedScalarPrefix output.val.table outputOwned root.val outputRoom
  have emptyFrames : stack.val.stack.frames.reverse=[] :=by
    apply List.length_eq_zero_iff.mp
    rw [List.length_reverse,RetainedTraversalStack.frames_length]
    exact stack.val.nodes_empty
  have initialFrames : pushed.val.frames.reverse=[(root.val,head.val)] :=by
    rw [RetainedTraversalStack.push_reverse,emptyFrames]
  have emptyOutput : output.val.table.values=[] :=by
    apply List.length_eq_zero_iff.mp
    rw [RetainedScalarPrefix.values_length]
    rfl
  have outNodes : output.val.table.span.Disjoint stack.val.nodes.span :=by
    have pairwise:=(List.pairwise_cons.mp stack.val.links_owned.2).2
    have separate:=(List.pairwise_cons.mp pairwise).1 output.val.table.span (List.mem_cons_self ..)
    rcases separate with before|after
    · exact Or.inr before
    · exact Or.inl after
  have outLinks : output.val.table.span.Disjoint stack.val.links.span :=by
    have separate:=(List.pairwise_cons.mp stack.val.links_owned.2).1 output.val.table.span
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases separate with before|after
    · exact Or.inr before
    · exact Or.inl after
  let initial : RetainedEulerState (total:=total.val) forest children ((eulerSubtree forest root).map Fin.val)
      (stack.val.links.span::stack.val.nodes.span::output.val.table.span::children.next.span::children.heads.span::childLive)
      output.val.table.span := {
    output:=appended.val
    output_owned:=appendRetainedScalarPrefix_owned _ _ _ _
    output_span:=appendRetainedScalarPrefix_span _ _ _ _
    stack:=pushed.val
    output_nodes:=by rw [appendRetainedScalarPrefix_span,(stack.val.stack.push_spans root head.val (children.first_le root) stackRoom).1];exact outNodes
    output_links:=by rw [appendRetainedScalarPrefix_span,(stack.val.stack.push_spans root head.val (children.first_le root) stackRoom).2];exact outLinks
    frames_valid:=by
      rw [initialFrames]
      exact RetainedEulerZipper.initial_valid forest children.buckets.chainFrom root head.val rootDepth (childCorrect root)
    tour:=by
      rw [RetainedScalarPrefix.append_values,emptyOutput,List.nil_append,initialFrames]
      simp only [RetainedEulerZipper.future,List.append_nil,List.singleton_append]
      exact (RetainedEulerZipper.child_tour forest children.buckets.chainFrom root head.val (childCorrect root)).symm }
  let result : RetainedEulerFrame forest children root := {
    after:=stack.val.after
    checkpoint:=checkpoint.val
    totalWord:=total.val
    total_eq:=totalEq
    outputSpan:=output.val.table.span
    output_header:=output.val.header_eq
    nodeSpan:=stack.val.nodes.span
    linkSpan:=stack.val.links.span
    state:=initial
    expected_length:=by
      rw [List.length_map,eulerSubtree_length,subtreeSize_root_of_all_anc forest allAncestor,totalEq]
    height_eq:=by
      change pushed.val.height=1
      rw [RetainedTraversalStack.push_height]
      change stack.val.nodes.written+1=1
      rw [stack.val.nodes_empty]
    written_eq:=by rw [appendRetainedScalarPrefix_written];rfl
    saved_eq:=by rw [checkpointScalarArena_saved];exact output.val.cursor_eq
    cursor_eq:=by rw [stack.val.cursor_eq,checkpointScalarArena_saved]
    kept_bounded:=by rw [checkpointScalarArena_saved];exact outputBounded }
  exact ⟨result,twice.trace++total.trace++reserveCall.trace++output.trace++checkpoint.trace++stackCall.trace++
    stack.trace++head.trace++pushed.trace++appended.trace⟩


theorem initializeRetainedEuler_cost {capacity : ℕ} (size : ℕ) {forest : RootedForest size}
    {parents : RetainedScalarArray capacity ℕ size} {childBefore : ScalarArena capacity}
    {childLive : List (ScalarSpan capacity)}
    (children : RetainedChildLists parents childBefore childLive) (root : Fin size)
    (rootDepth : forest.depth root=0) (allAncestor : ∀v,forest.IsAncestor root v)
    (childCorrect : ∀v : Fin size,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (space : children.after.cursor+3+(2*size-1)+3+size+3+size≤capacity) :
    (initializeRetainedEuler size children root rootDepth allAncestor childCorrect space).cost=61 :=by
  unfold initializeRetainedEuler Comp.cost
  simp only [List.length_append]
  change 1+1+1+11+2+1+24+5+10+5=61
  rfl

namespace RetainedEulerFrame
variable {capacity n : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    {forest : RootedForest n} {children : RetainedChildLists parents childBefore childLive} {root : Fin n}

theorem measure_le (frame : RetainedEulerFrame forest children root) :
    frame.state.measure≤4*n :=by
  have sizes:=congrArg List.length frame.state.tour
  simp only [List.length_append,RetainedScalarPrefix.values_length,frame.expected_length,frame.written_eq] at sizes
  unfold RetainedEulerState.measure RetainedEulerZipper.measure
  rw [List.length_reverse,RetainedTraversalStack.frames_length,frame.height_eq]
  have total:=frame.total_eq
  omega
end RetainedEulerFrame

end SSSP.Primitives
