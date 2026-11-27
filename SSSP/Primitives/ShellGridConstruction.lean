import SSSP.Model.CostModel
import Mathlib.Tactic

/-! Stored geometric grids built solely by repeated real doubling. Grid indices
are ordinary bounded counters; no real exponent or halving oracle is executed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def storedShellGridPrefix (logBase : ℕ) (anchor : ℝ) :
    ℕ → Comp (ℝ × Array ℝ)
  | 0 =>
    let first := Comp.emit .realCopy anchor
    let stored := Comp.emitN .arrayWrite 2 #[first.val]
    {val := (first.val,stored.val),trace := first.trace++stored.trace}
  | count+1 =>
    let previous := storedShellGridPrefix logBase anchor count
    let next := Comp.doubleReal logBase previous.val.1
    let stored := Comp.emitN .arrayWrite 2 (previous.val.2.push next.val)
    {val := (next.val,stored.val),trace := previous.trace++next.trace++stored.trace}

@[simp] theorem storedShellGridPrefix_size (logBase : ℕ) (anchor : ℝ) (count : ℕ) :
    (storedShellGridPrefix logBase anchor count).val.2.size=count+1 := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [storedShellGridPrefix,Comp.emitN_val,Array.size_push,ih]

@[simp] theorem storedShellGridPrefix_last (logBase : ℕ) (anchor : ℝ) (count : ℕ) :
    (storedShellGridPrefix logBase anchor count).val.1=anchor*((2 : ℝ)^logBase)^count := by
  induction count with
  | zero => simp [storedShellGridPrefix]
  | succ count ih =>
    simp only [storedShellGridPrefix,Comp.doubleReal_val,ih,pow_succ]
    ring

theorem storedShellGridPrefix_get (logBase : ℕ) (anchor : ℝ) (count i : ℕ) (hi : i<count+1) :
    ((storedShellGridPrefix logBase anchor count).val.2[i]'(by
      rw [storedShellGridPrefix_size];exact hi))=anchor*((2 : ℝ)^logBase)^i := by
  induction count with
  | zero => have hz : i=0 := by omega
            subst i
            simp [storedShellGridPrefix]
  | succ count ih =>
    by_cases h : i<count+1
    · have hprev : i<(storedShellGridPrefix logBase anchor count).val.2.size := by
        rw [storedShellGridPrefix_size];exact h
      simp only [storedShellGridPrefix,Comp.emitN_val,Array.getElem_push_lt hprev]
      exact ih h
    · have he : i=count+1 := by omega
      subst i
      simp only [storedShellGridPrefix,Comp.emitN_val]
      have hs := storedShellGridPrefix_size logBase anchor count
      simp only [Array.getElem_push,hs,lt_self_iff_false,↓reduceDIte]
      rw [Comp.doubleReal_val,storedShellGridPrefix_last,pow_succ]
      ring

@[simp] theorem storedShellGridPrefix_cost (logBase : ℕ) (anchor : ℝ) (count : ℕ) :
    (storedShellGridPrefix logBase anchor count).cost=3+(5*logBase+4)*count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold storedShellGridPrefix
    simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
    change (storedShellGridPrefix logBase anchor count).cost+(Comp.doubleReal logBase _).cost+2=_
    rw [ih,Comp.doubleReal_cost]
    simp only [Nat.mul_add,Nat.mul_one]
    omega

noncomputable def buildStoredShellGrid (logBase : ℕ) (anchor : ℝ) (count : ℕ) :
    Comp {grid : Array ℝ // grid.size=count+1 ∧
      ∀ i (hi : i<grid.size),grid[i]'hi=anchor*((2 : ℝ)^logBase)^i} :=
  let run := storedShellGridPrefix logBase anchor count
  {val := ⟨run.val.2,storedShellGridPrefix_size logBase anchor count,
    fun i hi => storedShellGridPrefix_get logBase anchor count i (by
      rw [storedShellGridPrefix_size] at hi;exact hi)⟩,trace := run.trace}

@[simp] theorem buildStoredShellGrid_cost (logBase : ℕ) (anchor : ℝ) (count : ℕ) :
    (buildStoredShellGrid logBase anchor count).cost=3+(5*logBase+4)*count :=
  storedShellGridPrefix_cost logBase anchor count

end SSSP.Primitives
