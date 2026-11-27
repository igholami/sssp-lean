import SSSP.Local.RetainedCorridorAdvance

/-! Counted two-cursor corridor maximum walk. The supplied fuel is an actual
loaded size word; its mathematical adequacy/sharp path bound is proved
separately. An exhausted loop returns its current register candidate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def walkCorridorMaximum (input : RetainedMSTSelectionInput G T root capacity live)
    (fuel : ℕ) (x y : Fin G.n) (best : CorridorCandidate G) : Comp (CorridorCandidate G) :=
  (Comp.emit .wordCmp (decide (x.val=y.val))).bindCertified fun same same_eq=>
  (Comp.branchValue same).bindCertified fun halted halted_eq=>
    if stopped : halted=true then Comp.pure best else
      have different : x≠y :=by
        intro equal
        apply stopped
        rw [halted_eq,Comp.branchValue_val,same_eq,Comp.emit_val]
        simp only [equal,decide_true]
      Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
        if exhausted : guard.val=true then Comp.pure best else
          have positive : 0<fuel :=by
            apply Nat.pos_of_ne_zero
            intro zero
            apply exhausted
            rw [guard.property,zero]
            rfl
          (Comp.wordSub fuel 1).bindCertified fun previous previous_eq=>
          Comp.bind (advanceCorridorMaximum input x y best different) fun next=>
            Comp.invoke fun _=>walkCorridorMaximum input previous next.left next.right next.best
termination_by fuel
decreasing_by rw [previous_eq,Comp.wordSub_val];omega

 theorem walkCorridorMaximum_refl (input : RetainedMSTSelectionInput G T root capacity live)
    (fuel : ℕ) (x : Fin G.n) (best : CorridorCandidate G) :
    (walkCorridorMaximum input fuel x x best).val=best ∧(walkCorridorMaximum input fuel x x best).cost=2 :=by
  rw [walkCorridorMaximum]
  simp only [Comp.bindCertified_val,Comp.bindCertified_cost,Comp.emit_val,Comp.emit_cost,Comp.branchValue_val,
    Comp.branchValue_cost,decide_true,↓reduceDIte,Comp.pure_val,Comp.pure_cost,and_self]

 theorem walkCorridorMaximum_cost (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀fuel (x y : Fin G.n) (best : CorridorCandidate G),
    (walkCorridorMaximum input fuel x y best).cost≤43*fuel+4 :=by
  intro fuel
  induction fuel with
  | zero=>
      intro x y best
      by_cases different : x≠y
      · have wordNe : x.val≠y.val:=fun same=>different (Fin.ext same)
        rw [walkCorridorMaximum]
        simp only [Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Comp.branchValue_cost,Comp.branchValue_val,
          wordNe,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bind_cost',Comp.wordZeroGuard_cost,
          Comp.wordZeroGuard_val,decide_true,Comp.pure_cost]
        omega
      · have same : x=y:=not_not.mp different
        subst y
        rw [(walkCorridorMaximum_refl input 0 x best).2]
        omega
  | succ fuel ih=>
      intro x y best
      by_cases different : x≠y
      · have wordNe : x.val≠y.val:=fun same=>different (Fin.ext same)
        let next:=(advanceCorridorMaximum input x y best different).val
        have step:=advanceCorridorMaximum_cost input x y best different
        have tail:=ih next.left next.right next.best
        rw [walkCorridorMaximum]
        simp only [Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Comp.branchValue_cost,Comp.branchValue_val,
          wordNe,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bind_cost',Comp.wordZeroGuard_cost,
          Comp.wordZeroGuard_val,Nat.add_one_ne_zero,Comp.wordSub_cost,Comp.wordSub_val,Nat.add_sub_cancel,
          Comp.invoke_cost]
        change 1+(1+(2+(1+((advanceCorridorMaximum input x y best different).cost+
          (1+(walkCorridorMaximum input fuel next.left next.right next.best).cost)))))≤_
        omega
      · have same : x=y:=not_not.mp different
        subst y
        rw [(walkCorridorMaximum_refl input (fuel+1) x best).2]
        omega

end SSSP.Local
