import SSSP.Local.RetainedCorridorTotals

/-! Erased one-step value equation for the executed combined corridor loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem walkCorridorTotals_succ_val (input : RetainedMSTSelectionInput G T root capacity live)
    (fuel : ℕ) (x y : Fin G.n) (best : CorridorCandidate G) (total : ℝ) (different : x≠y) :
    let next:=(advanceCorridorMaximum input x y best different).val
    (walkCorridorTotals input (fuel+1) x y best total).val=
      (walkCorridorTotals input fuel next.left next.right next.best (total+next.crossedWeight)).val :=by
  have wordNe : x.val≠y.val:=fun same=>different (Fin.ext same)
  dsimp only
  rw [walkCorridorTotals]
  simp only [Comp.bindCertified_val,Comp.emit_val,Comp.branchValue_val,wordNe,decide_false,
    Bool.false_eq_true,↓reduceDIte,Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,
    Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_val,Comp.realAdd_val]

end SSSP.Local
