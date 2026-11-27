import SSSP.Model.CostModel
import Mathlib.Tactic

/-! A finger search examines successive stored grid boundaries. A five-step
call suffices when a child's shell differs from its parent's by at most two. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def scanStoredShellFinger (grid : Array ℝ) (coordinate : ℝ) :
    (steps current : ℕ) → current+steps<grid.size → Comp ℕ
  | 0,current,_ => Comp.pure current
  | steps+1,current,hcap =>
    let next := Comp.emit .wordAdd (current+1)
    let boundary := Comp.emit .arrayRead (grid[next.val]'(by change current+1<grid.size;omega))
    let lower := Comp.realLt coordinate boundary.val
    let branch := Comp.emit .branch lower.val
    let remaining := Comp.emit .wordSub steps
    let result := if branch.val then Comp.pure current else
      scanStoredShellFinger grid coordinate remaining.val next.val (by change current+1+steps<grid.size;omega)
    {val := result.val,trace := next.trace++boundary.trace++lower.trace++branch.trace++remaining.trace++result.trace}

theorem scanStoredShellFinger_correct (grid : Array ℝ) (coordinate : ℝ)
    (hmono : ∀ i j : Fin grid.size,i.val≤j.val → grid[i.val]≤grid[j.val])
    (shell : ℕ) (hshell : shell+1<grid.size)
    (hlo : grid[shell]'(by omega)≤coordinate) (hhi : coordinate<grid[shell+1]'hshell)
    (steps current : ℕ) (hcap : current+steps<grid.size)
    (hstart : current≤shell) (hend : shell<current+steps) :
    (scanStoredShellFinger grid coordinate steps current hcap).val=shell := by
  induction steps generalizing current with
  | zero => omega
  | succ steps ih =>
    simp only [scanStoredShellFinger,Comp.emit_val,Comp.realLt]
    by_cases hnext : coordinate<grid[current+1]'(by omega)
    · simp only [hnext,decide_true,ite_true,Comp.pure_val]
      by_contra he
      have hj : current+1≤shell := by omega
      have hh := hmono ⟨current+1,by omega⟩ ⟨shell,by omega⟩ hj
      linarith
    · simp only [hnext,decide_false,Bool.false_eq_true,ite_false]
      have hj : current+1≤shell := by
        by_contra hn
        have he : shell=current := by omega
        subst shell
        exact hnext hhi
      exact ih (current+1) (by omega) hj (by omega)

theorem scanStoredShellFinger_cost (grid : Array ℝ) (coordinate : ℝ)
    (steps current : ℕ) (hcap : current+steps<grid.size) :
    (scanStoredShellFinger grid coordinate steps current hcap).cost≤5*steps := by
  induction steps generalizing current with
  | zero => rfl
  | succ steps ih =>
    unfold scanStoredShellFinger
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    change 1+1+1+1+1+(if decide (coordinate<grid[current+1]'(by omega)) then Comp.pure current
      else scanStoredShellFinger grid coordinate steps (current+1) (by omega)).cost≤_
    split_ifs
    · simp only [Comp.pure_cost];omega
    · have hh:=ih (current+1) (by omega);omega

end SSSP.Primitives
