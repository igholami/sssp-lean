import SSSP.Local.RetainedCorridorAdvance

/-! Counted two-cursor corridor maximum and length walk. The supplied fuel is an actual
loaded size word; its mathematical adequacy/sharp path bound is proved
separately. An exhausted loop returns its current register candidate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
structure CorridorTotals (G : Multigraph) where
  best : CorridorCandidate G
  length : ℝ

variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def walkCorridorTotals (input : RetainedMSTSelectionInput G T root capacity live)
    (fuel : ℕ) (x y : Fin G.n) (best : CorridorCandidate G) (total : ℝ) : Comp (CorridorTotals G) :=
  (Comp.emit .wordCmp (decide (x.val=y.val))).bindCertified fun same same_eq=>
  (Comp.branchValue same).bindCertified fun halted halted_eq=>
    if stopped : halted=true then Comp.pure ⟨best,total⟩ else
      have different : x≠y :=by
        intro equal
        apply stopped
        rw [halted_eq,Comp.branchValue_val,same_eq,Comp.emit_val]
        simp only [equal,decide_true]
      Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
        if exhausted : guard.val=true then Comp.pure ⟨best,total⟩ else
          have positive : 0<fuel :=by
            apply Nat.pos_of_ne_zero
            intro zero
            apply exhausted
            rw [guard.property,zero]
            rfl
          (Comp.wordSub fuel 1).bindCertified fun previous previous_eq=>
          Comp.bind (advanceCorridorMaximum input x y best different) fun next=>
          Comp.bind (Comp.realAdd total next.crossedWeight) fun sum=>
            Comp.invoke fun _=>walkCorridorTotals input previous next.left next.right next.best sum
termination_by fuel
decreasing_by rw [previous_eq,Comp.wordSub_val];omega

 theorem walkCorridorTotals_refl (input : RetainedMSTSelectionInput G T root capacity live)
    (fuel : ℕ) (x : Fin G.n) (best : CorridorCandidate G) (total : ℝ) :
    (walkCorridorTotals input fuel x x best total).val=⟨best,total⟩ ∧(walkCorridorTotals input fuel x x best total).cost=2 :=by
  rw [walkCorridorTotals]
  simp only [Comp.bindCertified_val,Comp.bindCertified_cost,Comp.emit_val,Comp.emit_cost,Comp.branchValue_val,
    Comp.branchValue_cost,decide_true,↓reduceDIte,Comp.pure_val,Comp.pure_cost,and_self]

 theorem walkCorridorTotals_cost (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀fuel (x y : Fin G.n) (best : CorridorCandidate G) (total : ℝ),
    (walkCorridorTotals input fuel x y best total).cost≤44*fuel+4 :=by
  intro fuel
  induction fuel with
  | zero=>
      intro x y best total
      by_cases different : x≠y
      · have wordNe : x.val≠y.val:=fun same=>different (Fin.ext same)
        rw [walkCorridorTotals]
        simp only [Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Comp.branchValue_cost,Comp.branchValue_val,
          wordNe,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bind_cost',Comp.wordZeroGuard_cost,
          Comp.wordZeroGuard_val,decide_true,Comp.pure_cost]
        omega
      · have same : x=y:=not_not.mp different
        subst y
        rw [(walkCorridorTotals_refl input 0 x best total).2]
        omega
  | succ fuel ih=>
      intro x y best total
      by_cases different : x≠y
      · have wordNe : x.val≠y.val:=fun same=>different (Fin.ext same)
        let next:=(advanceCorridorMaximum input x y best different).val
        have step:=advanceCorridorMaximum_cost input x y best different
        let nextTotal:=(Comp.realAdd total next.crossedWeight).val
        have tail:=ih next.left next.right next.best nextTotal
        rw [walkCorridorTotals]
        simp only [Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Comp.branchValue_cost,Comp.branchValue_val,
          wordNe,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bind_cost',Comp.wordZeroGuard_cost,
          Comp.wordZeroGuard_val,Nat.add_one_ne_zero,Comp.wordSub_cost,Comp.wordSub_val,Nat.add_sub_cancel,
          Comp.invoke_cost,Comp.realAdd_cost,Comp.realAdd_val]
        change 1+(1+(2+(1+((advanceCorridorMaximum input x y best different).cost+
          (1+(1+(walkCorridorTotals input fuel next.left next.right next.best nextTotal).cost))))))≤_
        omega
      · have same : x=y:=not_not.mp different
        subst y
        rw [(walkCorridorTotals_refl input (fuel+1) x best total).2]
        omega

end SSSP.Local
