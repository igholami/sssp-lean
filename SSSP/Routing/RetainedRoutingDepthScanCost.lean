import SSSP.Routing.RetainedRoutingDepthScan

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem writeRoutingDepth_cost {capacity size : ℕ} {live : List (ScalarSpan capacity)}
    (child : Fin size) (code : ℕ) (valid : code=0 ∨child.val+1<code ∧code≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths) :
    (writeRoutingDepth child code valid depths owned).cost≤12 :=by
  rw [writeRoutingDepth,Comp.bind_cost']
  split_ifs
  all_goals simp only [Comp.wordZeroGuard_cost,Comp.cost,List.length_append,Comp.emit,
    readRetainedScalar,writeRetainedScalar,List.length_cons,List.length_nil,Comp.wordZeroGuard_trace]
  all_goals omega

 theorem scanRoutingDepths_cost {capacity : ℕ} (size : ℕ)
    (readParent : Fin size→Comp ℕ) (valid : IncreasingRoutingParentWords readParent)
    {live : List (ScalarSpan capacity)} (remaining : ℕ) (bounds : remaining≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths)
    (B : ℕ) (body : ∀i,(readParent i).cost≤B) :
    (scanRoutingDepths size readParent valid remaining bounds depths owned).cost≤(B+18)*remaining+2 :=by
  induction remaining generalizing depths with
  | zero=>rw [scanRoutingDepths];simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ remaining ih=>
    let indexWord:=Comp.emit .wordSub (remaining+1-1)
    let child : Fin size:=⟨indexWord.val,by change remaining+1-1<size;omega⟩
    let code:=Comp.invoke fun _=>readParent child
    let written:=Comp.invoke fun _=>writeRoutingDepth child code.val (valid child) depths owned
    have writtenOwned : ScalarArrayOwnership live written.val.val :=by
      refine ⟨?_,owned.2⟩
      rw [written.val.property]
      exact owned.1
    have nextBound : indexWord.val≤size :=by change remaining+1-1≤size;omega
    have tail:=ih (by omega) written.val.val writtenOwned
    change (scanRoutingDepths size readParent valid indexWord.val nextBound written.val.val writtenOwned).cost≤
      (B+18)*remaining+2 at tail
    have writtenBound : written.cost≤13 :=by
      have h:=writeRoutingDepth_cost child code.val (valid child) depths owned
      dsimp only [written]
      rw [Comp.invoke_cost]
      omega
    have readBound : code.cost≤B+1 :=by
      have h:=body child
      dsimp only [code]
      rw [Comp.invoke_cost]
      omega
    have notStopped : ¬(Comp.wordZeroGuard (remaining+1)).val.val=true :=by
      rw [Comp.wordZeroGuard_val]
      simp
    have costEq : (scanRoutingDepths size readParent valid (remaining+1) bounds depths owned).cost=
        2+indexWord.cost+code.cost+written.cost+1+
          (scanRoutingDepths size readParent valid indexWord.val nextBound written.val.val writtenOwned).cost :=by
      rw [scanRoutingDepths,Comp.bind_cost',dif_neg notStopped,Comp.wordZeroGuard_cost]
      change 2+(indexWord.trace++code.trace++written.trace++[Op.call]++
        (scanRoutingDepths size readParent valid indexWord.val nextBound written.val.val writtenOwned).trace).length=_
      simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
      omega
    rw [costEq]
    have indexCost : indexWord.cost=1 :=rfl
    simp only [Nat.mul_succ]
    omega

end SSSP.Routing
