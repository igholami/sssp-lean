import SSSP.Local.RetainedCorridorTotalsStepValue
import SSSP.Local.RetainedCorridorAdvanceData

/-! The chosen maximum retains a real original parent-edge child handle at
all times, including after the complete actual path walk. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
attribute [local irreducible] CorridorCandidate.ParentWitness
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem walkCorridorTotals_zero_val (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (total : ℝ) :
    (walkCorridorTotals input 0 x y best total).val=⟨best,total⟩ :=by
  by_cases different : x≠y
  · have wordNe : x.val≠y.val:=fun same=>different (Fin.ext same)
    rw [walkCorridorTotals]
    simp only [Comp.bindCertified_val,Comp.emit_val,Comp.branchValue_val,wordNe,decide_false,Bool.false_eq_true,
      ↓reduceDIte,Comp.bind_val',Comp.wordZeroGuard_val,decide_true,Comp.pure_val]
  · have same : x=y:=not_not.mp different
    subst y
    exact (walkCorridorTotals_refl input 0 x best total).1

 theorem walkCorridorTotals_witness (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀fuel (x y : Fin G.n) (best : CorridorCandidate G) (total : ℝ),best.ParentWitness input→
      (walkCorridorTotals input fuel x y best total).val.best.ParentWitness input :=by
  intro fuel
  induction fuel with
  | zero=>
      intro x y best total valid
      rw [walkCorridorTotals_zero_val]
      exact valid
  | succ fuel ih=>
      intro x y best total valid
      by_cases different : x≠y
      · let next:=(advanceCorridorMaximum input x y best different).val
        have nextValid:=advanceCorridorMaximum_witness input x y best different valid
        have tail:=ih next.left next.right next.best (total+next.crossedWeight) nextValid
        rw [walkCorridorTotals_succ_val input fuel x y best total different]
        exact tail
      · have same : x=y:=not_not.mp different
        subst y
        rw [(walkCorridorTotals_refl input (fuel+1) x best total).1]
        exact valid

end SSSP.Local
