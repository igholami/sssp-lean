import SSSP.Primitives.RetainedHandleGroupPartition
import SSSP.Model.ControlPrimitives

/-! Scatter each contiguous equal-key group to its actual first handle.
Output columns are fixed owned storage; no functional-update lookup chain or
native search for a representative is executed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure PartitionScatterColumn {capacity v : ℕ} (live : List (ScalarSpan capacity)) where
  table : RetainedScalarArray capacity (Fin v) v
  owned : ScalarArrayOwnership live table

noncomputable def scatterPartitionInterval {capacity v : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin v) v) (orderOwned : ScalarArrayOwnership live order)
    (rep : Fin v) (fuel cursor : ℕ) (budget : cursor+fuel≤v)
    (out : PartitionScatterColumn (v:=v) live) (apart : order.span.Disjoint out.table.span) :
    Comp {next : PartitionScatterColumn (v:=v) live //next.table.span=out.table.span} :=
  (Comp.wordZeroGuard fuel).bind fun guard=>
  if stopped : guard.val=true then Comp.pure ⟨out,rfl⟩ else
    have positive : 0<fuel :=by
      by_contra not
      have zero : fuel=0 :=by omega
      exact stopped (by rw [guard.property,zero];rfl)
    let handle:=readRetainedScalar order orderOwned ⟨cursor,by omega⟩
    let written:=writeRetainedScalar out.table out.owned handle.val rep
    let next : PartitionScatterColumn (v:=v) live:={
      table:=written.val
      owned:=writeRetainedScalar_owned _ _ _ _ }
    let cursor':=Comp.emit .wordAdd (cursor+1)
    let fuel':=Comp.emit .wordSub (fuel-1)
    let rest:=scatterPartitionInterval order orderOwned rep fuel'.val cursor'.val
      (by change cursor+1+(fuel-1)≤v;omega) next
      (by change order.span.Disjoint written.val.span;rw [writeRetainedScalar_span];exact apart)
    ⟨⟨rest.val.val,rest.val.property.trans (writeRetainedScalar_span out.table out.owned handle.val rep)⟩,
      handle.trace++written.trace++cursor'.trace++fuel'.trace++[Op.call]++rest.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

theorem scatterPartitionInterval_cost {capacity v : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin v) v) (orderOwned : ScalarArrayOwnership live order)
    (rep : Fin v) (fuel cursor : ℕ) (budget : cursor+fuel≤v)
    (out : PartitionScatterColumn (v:=v) live) (apart : order.span.Disjoint out.table.span) :
    (scatterPartitionInterval order orderOwned rep fuel cursor budget out apart).cost≤13*fuel+2 :=by
  induction fuel generalizing cursor out with
  | zero=>rw [scatterPartitionInterval];simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [scatterPartitionInterval,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    let handle:=readRetainedScalar order orderOwned ⟨cursor,by omega⟩
    let written:=writeRetainedScalar out.table out.owned handle.val rep
    let next : PartitionScatterColumn (v:=v) live:={table:=written.val,owned:=writeRetainedScalar_owned _ _ _ _}
    have rest:=ih (cursor+1) (by omega) next
      (by change order.span.Disjoint written.val.span;rw [writeRetainedScalar_span];exact apart)
    have readCost:=readRetainedScalar_cost order orderOwned (⟨cursor,by omega⟩ : Fin v)
    have writeCost:=writeRetainedScalar_cost out.table out.owned handle.val rep
    dsimp only [next,written,handle] at rest writeCost
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    simp only [Comp.cost] at rest readCost writeCost
    omega

end SSSP.Routing
