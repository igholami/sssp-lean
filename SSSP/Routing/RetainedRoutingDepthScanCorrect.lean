import SSSP.Routing.RetainedRoutingDepthValues

/-! The descending scan computes any depth function satisfying the input
parent equations. These equations are erased correctness premises, not runtime
operands or operation-count assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem scanRoutingDepths_correct {capacity : ℕ} (size : ℕ)
    (readParent : Fin size→Comp ℕ) (valid : IncreasingRoutingParentWords readParent)
    (target : Fin size→ℕ)
    (root : ∀i,(readParent i).val=0 →target i=0)
    (parent : ∀i p,(readParent i).val=p.val+1 →target i=target p+1)
    {live : List (ScalarSpan capacity)} (remaining : ℕ) (bounds : remaining≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths)
    (processed : ∀i : Fin size,remaining ≤ i.val →depths.cells[i.val]'(by rw [depths.size_eq];exact i.isLt)=target i) :
    ∀x : Fin size,
      (scanRoutingDepths size readParent valid remaining bounds depths owned).val.val.cells[x.val]'(by
        rw [(scanRoutingDepths size readParent valid remaining bounds depths owned).val.val.size_eq];exact x.isLt)=target x :=by
  induction remaining generalizing depths with
  | zero=>
    rw [scanRoutingDepths]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
    intro x
    exact processed x (Nat.zero_le _)
  | succ remaining ih=>
    let indexWord:=Comp.emit .wordSub (remaining+1-1)
    let child : Fin size:=⟨indexWord.val,by change remaining+1-1<size;omega⟩
    have childVal : child.val=remaining :=by change remaining+1-1=remaining;omega
    let code:=Comp.invoke fun _=>readParent child
    let written:=Comp.invoke fun _=>writeRoutingDepth child code.val (valid child) depths owned
    have writtenOwned : ScalarArrayOwnership live written.val.val :=by
      refine ⟨?_,owned.2⟩
      rw [written.val.property]
      exact owned.1
    have nextBound : indexWord.val≤size :=by change remaining+1-1≤size;omega
    have afterInvariant : ∀i : Fin size,remaining ≤ i.val →written.val.val.cells[i.val]'(by
        rw [written.val.val.size_eq];exact i.isLt)=target i :=by
      intro i lower
      exact writeRoutingDepth_preserves child code.val (valid child) depths owned target (root child) (parent child)
        (fun j above=>processed j (by omega)) i (by omega)
    have tail:=ih (by omega) written.val.val writtenOwned afterInvariant
    have notStopped : ¬(Comp.wordZeroGuard (remaining+1)).val.val=true :=by
      rw [Comp.wordZeroGuard_val]
      simp
    rw [scanRoutingDepths,Comp.bind_val',dif_neg notStopped]
    change ∀x : Fin size,(scanRoutingDepths size readParent valid indexWord.val nextBound
      written.val.val writtenOwned).val.val.cells[x.val]'(by
        rw [(scanRoutingDepths size readParent valid indexWord.val nextBound written.val.val writtenOwned).val.val.size_eq]
        exact x.isLt)=target x
    exact tail

end SSSP.Routing
