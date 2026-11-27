import SSSP.Routing.RetainedRoutingMergeColumnsCost
import SSSP.Routing.RetainedRoutingUFPass

/-! Forward merge-forest pass over actual fixed-register event readers. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingMergeEvent (r : ℕ) where
  source : Fin r
  target : Fin r
  weight : ℝ
  band : ℕ

 def mergeEventEndpoints {r count : ℕ} (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (i : Fin count) : Comp (Fin r×Fin r) :=
  let event:=readEvent i
  ⟨(event.val.source,event.val.target),event.trace⟩

noncomputable def runRoutingMergePass {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (state : RoutingMergeColumns capacity r live) : Comp (RoutingMergeColumns capacity r live) :=
  (Comp.wordZeroGuard fuel).bind fun guard=>
  if stopped : guard.val=true then Comp.pure state else
    have positive : 0<fuel :=by
      by_contra not
      have zero : fuel=0 :=by omega
      exact stopped (by rw [guard.property,zero];rfl)
    let event:=Comp.invoke fun _=>readEvent ⟨cursor,by omega⟩
    let updated:=Comp.invoke fun _=>state.step (count:=count) event.val.source event.val.target event.val.weight event.val.band ⟨cursor,by omega⟩
    let next:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    let tail:=runRoutingMergePass readEvent remaining.val next.val (by change cursor+1+(fuel-1)≤count;omega) updated.val
    ⟨tail.val,event.trace++updated.trace++next.trace++remaining.trace++[Op.call]++tail.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

namespace RoutingMergeColumns
variable {capacity r count : ℕ} {live : List (ScalarSpan capacity)}

 theorem step_uf (state : RoutingMergeColumns capacity r live)
    (source target : Fin r) (weight : ℝ) (band : ℕ) (row : Fin count) :
    (state.step source target weight band row).val.uf=(state.uf.unite source target).val.current :=by
  unfold step
  dsimp only
  split_ifs <;> rfl

end RoutingMergeColumns

 theorem runRoutingMergePass_uf {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (state : RoutingMergeColumns capacity r live) :
    (runRoutingMergePass readEvent fuel cursor bounds state).val.uf=
      (runRetainedRoutingUFPass (mergeEventEndpoints readEvent) fuel cursor bounds state.uf).val :=by
  induction fuel generalizing cursor state with
  | zero=>rw [runRoutingMergePass,runRetainedRoutingUFPass];simp [Comp.bind_val',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [runRoutingMergePass,runRetainedRoutingUFPass]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val,Comp.emit_val,Nat.add_sub_cancel]
    rw [ih,RoutingMergeColumns.step_uf]
    rfl

end SSSP.Routing
