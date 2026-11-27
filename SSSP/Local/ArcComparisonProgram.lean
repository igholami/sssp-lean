import SSSP.Local.StateGraph

/-! Closed comparison/Boolean expressions for the constant-size radial arc
classification tests. Every comparison and Boolean operator is evaluated. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model

inductive ArcComparison where
  | literal (b : Bool)
  | wordEq (a b : ℕ)
  | wordLt (a b : ℕ)
  | realLt (a b : ℝ)
  | conjunction (a b : ArcComparison)
  | disjunction (a b : ArcComparison)

namespace ArcComparison
noncomputable def evaluate : ArcComparison → Comp Bool
  | .literal b => Comp.pure b
  | .wordEq a b => Comp.emit .wordCmp (decide (a=b))
  | .wordLt a b => Comp.emit .wordCmp (decide (a<b))
  | .realLt a b => Comp.emit .realCompare (decide (a<b))
  | .conjunction a b => Comp.bind a.evaluate fun x => Comp.bind b.evaluate fun y => Comp.emit .wordBit (x&&y)
  | .disjunction a b => Comp.bind a.evaluate fun x => Comp.bind b.evaluate fun y => Comp.emit .wordBit (x||y)

noncomputable def truth : ArcComparison → Prop
  | .literal b => b=true
  | .wordEq a b => a=b
  | .wordLt a b => a<b
  | .realLt a b => a<b
  | .conjunction a b => a.truth ∧ b.truth
  | .disjunction a b => a.truth ∨ b.truth

 def comparisons : ArcComparison → ℕ
  | .literal _ => 0
  | .wordEq _ _ | .wordLt _ _ | .realLt _ _ => 1
  | .conjunction a b | .disjunction a b => a.comparisons+b.comparisons+1

@[simp] theorem evaluate_correct (expression : ArcComparison) :
    expression.evaluate.val = true ↔ expression.truth := by
  induction expression <;> simp_all [evaluate,truth,Comp.bind_val',Comp.emit_val,Comp.pure_val]

@[simp] theorem evaluate_cost (expression : ArcComparison) : expression.evaluate.cost=expression.comparisons := by
  induction expression <;> simp_all [evaluate,comparisons,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost,Nat.add_assoc]
end ArcComparison
end SSSP.Local
