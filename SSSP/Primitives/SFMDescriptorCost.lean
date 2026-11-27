import SSSP.Primitives.SFMDescriptorVisits

/-! Actual scalar/control cost of descriptor construction, including rejected
nodes, recursive calls, prefix appends, and early capacity-failure branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

theorem buildRegisterDescriptor_cost_visits {capacity reserved nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height)
    (column : SFMNodePrefixColumn capacity reserved nodes live) :
    (buildRegisterDescriptor routing lower upper (height+1) node column).cost≤
      35*descriptorVisitsReference routing lower upper height node := by
  induction height generalizing node base column with
  | zero =>
    have hb := tree.bounds
    have ha := SFMNodePrefixColumn.appendChecked_cost column node
    rw [buildRegisterDescriptor]
    by_cases h1 : (routing.upper.view node).val≤lower <;>
      by_cases h2 : upper≤(routing.lower.view node).val <;>
      by_cases h3 : lower≤(routing.lower.view node).val <;>
      by_cases h4 : (routing.upper.view node).val≤upper <;>
      simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        Comp.bindCertified_val,Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,
        SFMHandleColumn.read_cost,SFMHandleColumn.read_val,Comp.wordLe_cost,Comp.wordLe_val,
        Comp.branchValue_cost,Comp.branchValue_val,Comp.wordSub_cost,Comp.wordSub_val,
        Comp.pure_cost,descriptorVisitsReference,Nat.add_sub_cancel,
        Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_true,decide_false,Bool.false_eq_true,dite_false,
        h1,h2,h3,h4,ite_true,ite_false,true_and,false_and] <;> omega
  | succ height ih =>
    have hl := ih _ _ tree.2.2.2.2.1 column
    have hr := fun next=>ih _ _ tree.2.2.2.2.2 next
    have ha := SFMNodePrefixColumn.appendChecked_cost column node
    rw [buildRegisterDescriptor]
    cases first : (buildRegisterDescriptor routing lower upper (height+1) (routing.left.view node) column).val with
    | none =>
      by_cases h1 : (routing.upper.view node).val≤lower <;>
        by_cases h2 : upper≤(routing.lower.view node).val <;>
        by_cases h3 : lower≤(routing.lower.view node).val <;>
        by_cases h4 : (routing.upper.view node).val≤upper <;>
        simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
          Comp.bindCertified_val,Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,
          SFMHandleColumn.read_cost,SFMHandleColumn.read_val,Comp.wordLe_cost,Comp.wordLe_val,
          Comp.branchValue_cost,Comp.branchValue_val,Comp.wordSub_cost,Comp.wordSub_val,
          Comp.pure_cost,descriptorVisitsReference,Nat.add_sub_cancel,
          Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_true,decide_false,
          Bool.false_eq_true,dite_false,h1,h2,h3,h4,ite_true,ite_false,true_and,false_and,first] <;> omega
    | some next =>
      have right := hr next
      by_cases h1 : (routing.upper.view node).val≤lower <;>
        by_cases h2 : upper≤(routing.lower.view node).val <;>
        by_cases h3 : lower≤(routing.lower.view node).val <;>
        by_cases h4 : (routing.upper.view node).val≤upper <;>
        simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
          Comp.bindCertified_val,Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,
          SFMHandleColumn.read_cost,SFMHandleColumn.read_val,Comp.wordLe_cost,Comp.wordLe_val,
          Comp.branchValue_cost,Comp.branchValue_val,Comp.wordSub_cost,Comp.wordSub_val,
          Comp.pure_cost,descriptorVisitsReference,Nat.add_sub_cancel,
          Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_true,decide_false,
          Bool.false_eq_true,dite_false,h1,h2,h3,h4,ite_true,ite_false,true_and,false_and,first] <;> omega

/-- This bound is derived from the complete-tree boundary-path theorem and
from every operation in the executed traversal, not supplied as a budget. -/
theorem buildRegisterDescriptor_cost {capacity reserved nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height)
    (column : SFMNodePrefixColumn capacity reserved nodes live) :
    (buildRegisterDescriptor routing lower upper (height+1) node column).cost≤280*height+35 := by
  have hc := buildRegisterDescriptor_cost_visits routing lower upper height node base tree column
  have hv := (descriptorVisits_bound routing lower upper height node base tree).1
  omega

end SSSP.Primitives
