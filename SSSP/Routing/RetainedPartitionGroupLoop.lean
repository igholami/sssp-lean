import SSSP.Routing.RetainedPartitionGroupStep

/-! Tail scan over cached group-count and boundary columns. Only the current
part and parent column versions are retained across a transition. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def scatterPartitionGroups {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive live : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive)
    (partition : GroupRangePartition groups.columns groups.count.val)
    (strict : ∀ g : Fin v,g.val<groups.count.val→ groups.columns.lo g<groups.columns.hi g)
    (contained : ∀ span ∈ groups.inventory,span∈live)
    (fuel cursor : ℕ) (budget : cursor+fuel=groups.count.val)
    (out : PartitionScatterState (v:=v) live)
    (sourceApart : ∀ span ∈ groups.inventory,
      span.Disjoint out.part.table.span ∧ span.Disjoint out.parent.table.span) :
    Comp {next : PartitionScatterState (v:=v) live //
      next.part.table.span=out.part.table.span ∧next.parent.table.span=out.parent.table.span} :=
  (Comp.wordZeroGuard fuel).bind fun guard=>
  if stopped : guard.val=true then Comp.pure ⟨out,rfl,rfl⟩ else
    have positive : 0<fuel :=by
      by_contra not
      have zero : fuel=0 :=by omega
      exact stopped (by rw [guard.property,zero];rfl)
    let group : Fin groups.count.val:=⟨cursor,by omega⟩
    let step:=scatterPartitionGroup groups partition strict contained group out sourceApart
    let nextCursor:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    have nextApart : ∀ span ∈ groups.inventory,
        span.Disjoint step.val.val.part.table.span ∧ span.Disjoint step.val.val.parent.table.span :=by
      intro span member
      rw [step.val.property.1,step.val.property.2]
      exact sourceApart span member
    let rest:=scatterPartitionGroups groups partition strict contained remaining.val nextCursor.val
      (by change cursor+1+(fuel-1)=groups.count.val;omega) step.val.val nextApart
    ⟨⟨rest.val.val,rest.val.property.1.trans step.val.property.1,
      rest.val.property.2.trans step.val.property.2⟩,
      [Op.call]++step.trace++nextCursor.trace++remaining.trace++[Op.call]++rest.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega


/-- Erased measure for the length of the suffix still to be scattered. -/
def partitionGroupOffset {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive) (cursor : ℕ) : ℕ :=
  if used : cursor<groups.count.val then
    groups.columns.lo ⟨cursor,by have:=groups.count.isLt;omega⟩ else v

theorem partitionGroupOffset_step {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive)
    (partition : GroupRangePartition groups.columns groups.count.val)
    (group : Fin groups.count.val) :
    partitionGroupOffset groups group.val=(groups.readStart group).val ∧
    partitionGroupOffset groups (group.val+1)=(groups.readEnd group).val ∧
    (groups.readStart group).val≤(groups.readEnd group).val ∧(groups.readEnd group).val≤v :=by
  let row : Fin v:=⟨group.val,by have:=groups.count.isLt;have:=group.isLt;omega⟩
  have used : row.val<groups.count.val :=group.isLt
  have startEq : (groups.readStart group).val=groups.columns.lo row :=readRetainedScalar_val _ _ _
  have stopEq : (groups.readEnd group).val=groups.columns.hi row :=readRetainedScalar_val _ _ _
  have valid:=partition.valid row used
  change groups.columns.lo row≤groups.columns.hi row ∧groups.columns.hi row≤v at valid
  refine ⟨?_,?_,by omega,by omega⟩
  · simp only [partitionGroupOffset,group.isLt,↓reduceDIte]
    exact startEq.symm
  · by_cases next : group.val+1<groups.count.val
    · simp only [partitionGroupOffset,next,↓reduceDIte]
      exact (partition.adjacent row next).symm.trans stopEq.symm
    · simp only [partitionGroupOffset,next,↓reduceDIte]
      exact (partition.last row (by have:=group.isLt;change row.val+1=groups.count.val;dsimp only [row];omega)).symm.trans stopEq.symm

theorem scatterPartitionGroups_cost {capacity v : ℕ} {before : ScalarArena capacity}
    {oldLive live : List (ScalarSpan capacity)}
    (groups : RetainedHandleGroups v v v v before oldLive)
    (partition : GroupRangePartition groups.columns groups.count.val)
    (strict : ∀ g : Fin v,g.val<groups.count.val→ groups.columns.lo g<groups.columns.hi g)
    (contained : ∀ span ∈ groups.inventory,span∈live)
    (fuel cursor : ℕ) (budget : cursor+fuel=groups.count.val)
    (out : PartitionScatterState (v:=v) live)
    (sourceApart : ∀ span ∈ groups.inventory,
      span.Disjoint out.part.table.span ∧ span.Disjoint out.parent.table.span) :
    (scatterPartitionGroups groups partition strict contained fuel cursor budget out sourceApart).cost≤
      30*fuel+13*(v-partitionGroupOffset groups cursor)+2 :=by
  induction fuel generalizing cursor out with
  | zero=>rw [scatterPartitionGroups];simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [scatterPartitionGroups,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    let group : Fin groups.count.val:=⟨cursor,by omega⟩
    let step:=scatterPartitionGroup groups partition strict contained group out sourceApart
    have nextApart : ∀ span ∈ groups.inventory,
        span.Disjoint step.val.val.part.table.span ∧ span.Disjoint step.val.val.parent.table.span :=by
      intro span member
      rw [step.val.property.1,step.val.property.2]
      exact sourceApart span member
    have tailBound:=ih (cursor+1) (by omega) step.val.val nextApart
    have stepBound:=scatterPartitionGroup_cost groups partition strict contained group out sourceApart
    have offsets:=partitionGroupOffset_step groups partition group
    dsimp only [step,group] at tailBound stepBound offsets
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    simp only [Comp.cost] at tailBound stepBound
    omega

end SSSP.Routing
