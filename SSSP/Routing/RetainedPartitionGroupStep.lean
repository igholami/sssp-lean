import SSSP.Routing.RetainedPartitionScatterProperties
import SSSP.Primitives.RetainedHandleGroupStrict

/-! One actual retained equal-key group writes the representative's parent,
then scatters that representative to every handle in the group's interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure PartitionScatterState {capacity v : ℕ} (live : List (ScalarSpan capacity)) where
  part : PartitionScatterColumn (v:=v) live
  parent : PartitionScatterColumn (v:=v) live
  separate : part.table.span.Disjoint parent.table.span

noncomputable def scatterPartitionGroup {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive live : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive)
    (partition : GroupRangePartition groups.columns groups.count.val)
    (strict : ∀ g : Fin v, g.val<groups.count.val→ groups.columns.lo g<groups.columns.hi g)
    (contained : ∀ span ∈ groups.inventory,span∈live)
    (group : Fin groups.count.val) (out : PartitionScatterState (v:=v) live)
    (sourceApart : ∀ span ∈ groups.inventory,
      span.Disjoint out.part.table.span ∧ span.Disjoint out.parent.table.span) :
    Comp {next : PartitionScatterState (v:=v) live //
      next.part.table.span=out.part.table.span ∧next.parent.table.span=out.parent.table.span} :=by
  let start:=groups.readStart group
  let stop:=groups.readEnd group
  let row : Fin v:=⟨group.val,by have:=groups.count.isLt;have:=group.isLt;omega⟩
  have used : row.val<groups.count.val :=group.isLt
  have startEq : start.val=groups.columns.lo row :=readRetainedScalar_val _ _ _
  have stopEq : stop.val=groups.columns.hi row :=readRetainedScalar_val _ _ _
  have range:=partition.valid row used
  change groups.columns.lo row≤groups.columns.hi row ∧ groups.columns.hi row≤v at range
  have nonempty:=strict row used
  have position : start.val<v :=by omega
  let length:=Comp.emit .wordSub (stop.val-start.val)
  let first : Fin v:=⟨start.val,position⟩
  have orderOwned : ScalarArrayOwnership live groups.keys.sorted.output :=
    ⟨contained _ groups.order_owned.1,out.part.owned.2⟩
  have keyOwned : ScalarArrayOwnership live groups.keys.first.table :=by
    refine ⟨contained _ ?_,out.part.owned.2⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ groups.keys.first_owned.1)
  let representative:=readRetainedScalar groups.keys.sorted.output orderOwned first
  let parent:=readRetainedScalar groups.keys.first.table keyOwned first
  let parentWritten:=writeRetainedScalar out.parent.table out.parent.owned representative.val parent.val
  let partRun:=scatterPartitionInterval groups.keys.sorted.output orderOwned representative.val
    length.val start.val (by change start.val+(stop.val-start.val)≤v;omega) out.part
    (sourceApart _ groups.order_owned.1).1
  let next : PartitionScatterState (v:=v) live:={
    part:=partRun.val.val
    parent:={table:=parentWritten.val,owned:=writeRetainedScalar_owned _ _ _ _}
    separate:=by rw [partRun.val.property,writeRetainedScalar_span];exact out.separate }
  exact ⟨⟨next,partRun.val.property,writeRetainedScalar_span _ out.parent.owned _ _⟩,
    start.trace++stop.trace++length.trace++representative.trace++parent.trace++parentWritten.trace++
      [Op.call]++partRun.trace⟩


theorem scatterPartitionGroup_cost {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive live : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive)
    (partition : GroupRangePartition groups.columns groups.count.val)
    (strict : ∀ g : Fin v,g.val<groups.count.val→ groups.columns.lo g<groups.columns.hi g)
    (contained : ∀ span ∈ groups.inventory,span∈live)
    (group : Fin groups.count.val) (out : PartitionScatterState (v:=v) live)
    (sourceApart : ∀ span ∈ groups.inventory,
      span.Disjoint out.part.table.span ∧ span.Disjoint out.parent.table.span) :
    (scatterPartitionGroup groups partition strict contained group out sourceApart).cost≤
      13*((groups.readEnd group).val-(groups.readStart group).val)+24 :=by
  let start:=groups.readStart group
  let stop:=groups.readEnd group
  let row : Fin v:=⟨group.val,by have:=groups.count.isLt;have:=group.isLt;omega⟩
  have used : row.val<groups.count.val :=group.isLt
  have startEq : start.val=groups.columns.lo row :=readRetainedScalar_val _ _ _
  have stopEq : stop.val=groups.columns.hi row :=readRetainedScalar_val _ _ _
  have range:=partition.valid row used
  change groups.columns.lo row≤groups.columns.hi row ∧ groups.columns.hi row≤v at range
  have nonempty:=strict row used
  have position : start.val<v :=by omega
  have orderOwned : ScalarArrayOwnership live groups.keys.sorted.output :=
    ⟨contained _ groups.order_owned.1,out.part.owned.2⟩
  let first : Fin v:=⟨start.val,position⟩
  have intervalBound:=scatterPartitionInterval_cost groups.keys.sorted.output orderOwned
    (readRetainedScalar groups.keys.sorted.output orderOwned first).val
    (stop.val-start.val) start.val (by omega) out.part (sourceApart _ groups.order_owned.1).1
  unfold scatterPartitionGroup
  dsimp only [id]
  dsimp only [start,stop,first,RetainedHandleGroups.readStart,RetainedHandleGroups.readEnd,readRetainedScalar,Comp.emit] at intervalBound
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Nat.add_sub_cancel_left,Nat.add_zero,
    RetainedHandleGroups.readStart,RetainedHandleGroups.readEnd,readRetainedScalar,writeRetainedScalar]
  simp only [Comp.cost,Nat.add_sub_cancel_left,Nat.add_zero] at intervalBound
  omega

end SSSP.Routing
