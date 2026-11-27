import SSSP.Model.ControlPrimitives

/-! Inline dispatch for registered routines with an explicit failure result.
The callback receives only erased provenance about the actual returned value.
A generic result lemma avoids normalizing large descriptor routines in callers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def bindRegisteredOption {α β : Type} (first : Comp (Option α))
    (next : (value : α)→ first.val=some value→ Comp (Option β)) : Comp (Option β) :=
  first.bindCertified fun result hresult=>
  (Comp.branchValue result).bindCertified fun selected hselected=>
    match found : selected with
    | none=>Comp.pure none
    | some value=>next value (by
        have same:=hresult.symm.trans hselected.symm
        simpa only [Comp.branchValue_val,found] using same)

theorem bindRegisteredOption_some {α β : Type} (first : Comp (Option α))
    (next : (value : α)→ first.val=some value→ Comp (Option β)) (output : β)
    (run : (bindRegisteredOption first next).val=some output) :
    ∃ value,∃ found : first.val=some value,(next value found).val=some output := by
  cases first with
  | mk result trace =>
    cases result with
    | none=>simp only [bindRegisteredOption,Comp.bindCertified_val,Comp.branchValue_val,Comp.pure_val,reduceCtorEq] at run
    | some value=>
      exact ⟨value,rfl,by simpa only [bindRegisteredOption,Comp.bindCertified_val,Comp.branchValue_val] using run⟩

theorem bindRegisteredOption_val_of_some {α β : Type} (first : Comp (Option α))
    (next : (value : α)→ first.val=some value→ Comp (Option β)) (value : α)
    (found : first.val=some value) :
    (bindRegisteredOption first next).val=(next value found).val := by
  cases first with
  | mk result trace =>
    cases result with
    | none=>cases found
    | some actual=>
      have same : actual=value:=Option.some.inj found
      subst actual
      rfl

theorem bindRegisteredOption_cost_of_some {α β : Type} (first : Comp (Option α))
    (next : (value : α)→ first.val=some value→ Comp (Option β)) (value : α)
    (found : first.val=some value) :
    (bindRegisteredOption first next).cost=first.cost+1+(next value found).cost := by
  cases first with
  | mk result trace =>
    cases result with
    | none=>cases found
    | some actual=>
      have same : actual=value:=Option.some.inj found
      subst actual
      simp only [bindRegisteredOption,Comp.bindCertified_cost,Comp.bindCertified_val,
        Comp.branchValue_cost,Comp.branchValue_val]
      omega

theorem bindRegisteredOption_pure_cost {α β : Type} (first : Comp (Option α))
    (make : (value : α) → first.val=some value → β) :
    (bindRegisteredOption first (fun value found=>Comp.pure (some (make value found)))).cost=first.cost+1 := by
  cases first with
  | mk result trace=>
    cases result <;>
      simp only [bindRegisteredOption,Comp.bindCertified_cost,Comp.bindCertified_val,
        Comp.branchValue_cost,Comp.branchValue_val,Comp.pure_cost] <;> omega

end SSSP.Primitives
