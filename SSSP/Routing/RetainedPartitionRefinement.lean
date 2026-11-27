import SSSP.Routing.RetainedPartitionGroupLoop
import SSSP.Primitives.RetainedScalarGeneration

/-! Concrete output columns for one FRT partition refinement. The source
sorted groups are immutable; only the returned current part/parent versions
remain readable. Initial identity versions are not retained in the result. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedPartitionRefinement {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive) where
  part : RetainedScalarArray capacity (Fin v) v
  parent : RetainedScalarArray capacity (Fin v) v
  after : ScalarArena capacity
  partOwned : ScalarArrayOwnership (parent.span::part.span::groups.inventory) part
  parentOwned : ScalarArrayOwnership (parent.span::part.span::groups.inventory) parent
  separate : part.span.Disjoint parent.span
  bounded : ∀span∈parent.span::part.span::groups.inventory,span.limit≤after.cursor
  cursor_eq : after.cursor=groups.after.cursor+6+2*v

noncomputable def buildRetainedPartitionRefinement {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive)
    (partition : GroupRangePartition groups.columns groups.count.val)
    (strict : ∀ g : Fin v,g.val<groups.count.val→ groups.columns.lo g<groups.columns.hi g)
    (space : groups.after.cursor+6+2*v≤capacity) : Comp (RetainedPartitionRefinement groups) :=by
  let initializedPart:=Comp.invoke fun _=>generateRetainedScalarArray (.index v) groups.after groups.inventory
    groups.bounded groups.endsOwned.2 v (by omega) (fun i=>Comp.emit .wordAdd i)
  let initializedParent:=Comp.invoke fun _=>generateRetainedScalarArray (.index v) initializedPart.val.after
    (initializedPart.val.table.span::groups.inventory) initializedPart.val.live_bounded initializedPart.val.owned.2 v
    (by have:=initializedPart.val.after_cursor;omega) (fun i=>Comp.emit .wordAdd i)
  let live:=initializedParent.val.table.span::initializedPart.val.table.span::groups.inventory
  let state : PartitionScatterState (v:=v) live:={
    part:={table:=initializedPart.val.table,owned:=initializedParent.val.preserveOwnership _ initializedPart.val.owned}
    parent:={table:=initializedParent.val.table,owned:=initializedParent.val.owned}
    separate:=Or.inl (initializedParent.val.old_before _ (List.mem_cons_self ..)) }
  have contained : ∀span∈groups.inventory,span∈live :=by
    intro span member
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
  have sourceApart : ∀span∈groups.inventory,
      span.Disjoint state.part.table.span ∧span.Disjoint state.parent.table.span :=by
    intro span member
    exact ⟨Or.inl (initializedPart.val.old_before span member),
      Or.inl (initializedParent.val.old_before span (List.mem_cons_of_mem _ member))⟩
  let zero:=Comp.emit .wordAdd (0:ℕ)
  let run:=Comp.invoke fun _=>scatterPartitionGroups groups partition strict contained groups.count.val zero.val
    (by change 0+groups.count.val=groups.count.val;omega) state sourceApart
  have partSpan : run.val.val.part.table.span=initializedPart.val.table.span :=run.val.property.1
  have parentSpan : run.val.val.parent.table.span=initializedParent.val.table.span :=run.val.property.2
  have cursorEq : initializedParent.val.after.cursor=groups.after.cursor+6+2*v :=by
    have first:=initializedPart.val.after_cursor
    have second:=initializedParent.val.after_cursor
    omega
  exact ⟨{
    part:=run.val.val.part.table
    parent:=run.val.val.parent.table
    after:=initializedParent.val.after
    partOwned:=by
      have owned:=run.val.val.part.owned
      simpa only [partSpan,parentSpan] using owned
    parentOwned:=by
      have owned:=run.val.val.parent.owned
      simpa only [partSpan,parentSpan] using owned
    separate:=run.val.val.separate
    bounded:=by simpa only [partSpan,parentSpan] using initializedParent.val.live_bounded
    cursor_eq:=cursorEq },initializedPart.trace++initializedParent.trace++zero.trace++run.trace⟩


theorem buildRetainedPartitionRefinement_cost {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive)
    (partition : GroupRangePartition groups.columns groups.count.val)
    (strict : ∀ g : Fin v,g.val<groups.count.val→ groups.columns.lo g<groups.columns.hi g)
    (space : groups.after.cursor+6+2*v≤capacity) :
    (buildRetainedPartitionRefinement groups partition strict space).cost≤63*v+36 :=by
  have generator : ∀(arena : ScalarArena capacity) (live : List (ScalarSpan capacity))
      (bounded : ∀span∈live,span.limit≤arena.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
      (room : arena.cursor+3+v≤capacity),
      (generateRetainedScalarArray (.index v) arena live bounded disjoint v room
        (fun i=>Comp.emit .wordAdd i)).cost≤10*v+15 :=by
    intro arena live bounded disjoint room
    exact generateRetainedScalarArray_cost _ _ _ _ _ _ _ _ 1 (fun _=>le_rfl)
  have loop : ∀(live : List (ScalarSpan capacity))
      (contained : ∀span∈groups.inventory,span∈live)
      (out : PartitionScatterState (v:=v) live)
      (sourceApart : ∀span∈groups.inventory,
        span.Disjoint out.part.table.span ∧span.Disjoint out.parent.table.span),
      (scatterPartitionGroups groups partition strict contained groups.count.val 0 (by omega) out sourceApart).cost≤43*v+2 :=by
    intro live contained out sourceApart
    have actual:=scatterPartitionGroups_cost groups partition strict contained groups.count.val 0 (by omega) out sourceApart
    have count:=groups.count.isLt
    have suffix:=Nat.sub_le v (partitionGroupOffset groups 0)
    omega
  let initializedPart:=generateRetainedScalarArray (.index v) groups.after groups.inventory
    groups.bounded groups.endsOwned.2 v (by omega) (fun i=>Comp.emit .wordAdd i)
  let initializedParent:=generateRetainedScalarArray (.index v) initializedPart.val.after
    (initializedPart.val.table.span::groups.inventory) initializedPart.val.live_bounded initializedPart.val.owned.2 v
    (by have:=initializedPart.val.after_cursor;omega) (fun i=>Comp.emit .wordAdd i)
  let live:=initializedParent.val.table.span::initializedPart.val.table.span::groups.inventory
  let state : PartitionScatterState (v:=v) live:={
    part:={table:=initializedPart.val.table,owned:=initializedParent.val.preserveOwnership _ initializedPart.val.owned}
    parent:={table:=initializedParent.val.table,owned:=initializedParent.val.owned}
    separate:=Or.inl (initializedParent.val.old_before _ (List.mem_cons_self ..)) }
  have contained : ∀span∈groups.inventory,span∈live :=by
    intro span member
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
  have sourceApart : ∀span∈groups.inventory,
      span.Disjoint state.part.table.span ∧span.Disjoint state.parent.table.span :=by
    intro span member
    exact ⟨Or.inl (initializedPart.val.old_before span member),
      Or.inl (initializedParent.val.old_before span (List.mem_cons_of_mem _ member))⟩
  have firstCost:=generator groups.after groups.inventory groups.bounded groups.endsOwned.2 (by omega)
  have secondCost:=generator initializedPart.val.after (initializedPart.val.table.span::groups.inventory)
    initializedPart.val.live_bounded initializedPart.val.owned.2 (by have:=initializedPart.val.after_cursor;omega)
  have runCost:=loop live contained state sourceApart
  dsimp only [initializedPart,initializedParent,live,state] at secondCost runCost
  have zeroTrace : (Comp.emit Op.wordAdd (0:ℕ)).trace.length=1 :=rfl
  unfold buildRetainedPartitionRefinement
  simp only [Comp.invoke_val,Comp.cost,List.length_append,Comp.invoke_trace,Comp.emit_val,zeroTrace,
    List.length_cons,List.length_nil]
  simp only [Comp.cost] at firstCost secondCost runCost
  omega

end SSSP.Routing
