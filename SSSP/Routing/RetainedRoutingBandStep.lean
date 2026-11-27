import SSSP.Primitives.RetainedScalarGeneration
import SSSP.Model.ControlPrimitives

/-! Actual band assignment state: two scalar columns and fixed registers.
`processed` is an erased prefix index. Anchor counts, band IDs and real upper
bounds used by execution are explicit returned registers. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingBandColumns (capacity n processed : ℕ) (live : List (ScalarSpan capacity)) where
  anchors : RetainedScalarArray capacity ℝ n
  assigned : RetainedScalarArray capacity ℕ n
  anchorsOwned : ScalarArrayOwnership live anchors
  assignedOwned : ScalarArrayOwnership live assigned
  separate : anchors.span.Disjoint assigned.span
  used : ℕ
  used_le : used≤processed
  currentBand : ℕ
  current_valid : 0<used →currentBand<used
  upper : ℝ

namespace RoutingBandColumns
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def reset (cursor : Fin n) (state : RoutingBandColumns capacity n cursor.val live)
    (exponent : ℕ) (weight : ℝ) : Comp (RoutingBandColumns capacity n (cursor.val+1) live) :=by
  let upper:=Comp.invoke fun _=>Comp.doubleReal exponent weight
  let anchors:=writeRetainedScalar state.anchors state.anchorsOwned ⟨state.used,by have:=state.used_le;omega⟩ weight
  let assigned:=writeRetainedScalar state.assigned state.assignedOwned cursor state.used
  let count:=Comp.emit .wordAdd (state.used+1)
  exact ⟨{
    anchors:=anchors.val,assigned:=assigned.val
    anchorsOwned:=writeRetainedScalar_owned _ _ _ _,assignedOwned:=writeRetainedScalar_owned _ _ _ _
    separate:=by simp only [anchors,assigned,writeRetainedScalar_span];exact state.separate
    used:=count.val,used_le:=by change state.used+1≤cursor.val+1;have:=state.used_le;omega
    currentBand:=state.used,current_valid:=by intro positive;change state.used<state.used+1;omega
    upper:=upper.val },upper.trace++anchors.trace++assigned.trace++count.trace⟩

noncomputable def process (cursor : Fin n) (state : RoutingBandColumns capacity n cursor.val live)
    (exponent : ℕ) (weight : ℝ) : Comp (RoutingBandColumns capacity n (cursor.val+1) live) :=by
  let empty:=Comp.wordZeroGuard state.used
  let run : Comp (RoutingBandColumns capacity n (cursor.val+1) live) :=if empty.val.val then
    Comp.invoke fun _=>reset cursor state exponent weight
  else
    let compared:=Comp.realLt weight state.upper
    let branch:=Comp.emit .branch compared.val
    let outcome : Comp (RoutingBandColumns capacity n (cursor.val+1) live) :=if branch.val then by
      let assigned:=writeRetainedScalar state.assigned state.assignedOwned cursor state.currentBand
      let current : RoutingBandColumns capacity n (cursor.val+1) live :={
        anchors:=state.anchors,assigned:=assigned.val,anchorsOwned:=state.anchorsOwned
        assignedOwned:=writeRetainedScalar_owned _ _ _ _
        separate:=by rw [writeRetainedScalar_span];exact state.separate
        used:=state.used,used_le:=by have:=state.used_le;omega
        currentBand:=state.currentBand,current_valid:=state.current_valid,upper:=state.upper }
      exact ⟨current,assigned.trace⟩
    else Comp.invoke fun _=>reset cursor state exponent weight
    ⟨outcome.val,compared.trace++branch.trace++outcome.trace⟩
  exact ⟨run.val,empty.trace++run.trace⟩

end RoutingBandColumns
end SSSP.Routing
