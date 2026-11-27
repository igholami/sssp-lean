import SSSP.Primitives.RegisterKeyAccess
import SSSP.Primitives.RegisterKeyOperations
import SSSP.Model.While

/-! Range minima over retained signed key columns. The executed loop uses a
word cursor and actual comparisons; its natural measure appears only in the
erased termination proof. No range list or mathematical minimum is executed.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RegisterMinimumCursor (upper k : ℕ) where
  cursor : ℕ
  cursor_le : cursor ≤ upper
  best : RegisterKeyEntry k

noncomputable def registerMinimumStep {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (upper : ℕ) (hupper : upper ≤ slots)
    (current : RegisterMinimumCursor upper k) :
    Comp (RegisterKeyEntry k ⊕ RegisterMinimumCursor upper k) :=
  (Comp.wordLt current.cursor upper).bindCertified fun before hbefore =>
  (Comp.branchValue before).bindCertified fun selected hselected =>
    if active : selected = true then by
      have hc : current.cursor < upper := of_decide_eq_true
        ((hbefore.symm.trans hselected.symm).trans active)
      let i : Fin slots := ⟨current.cursor, lt_of_lt_of_le hc hupper⟩
      exact Comp.bind (Comp.invoke fun _ => columns.read i) fun candidate =>
        Comp.bind (Comp.invoke fun _ => RegisterKeyEntry.compMin current.best candidate) fun best =>
        (Comp.wordAdd current.cursor 1).bindCertified fun next hnext =>
          Comp.pure (.inr ⟨next, by rw [hnext, Comp.wordAdd_val]; omega, best⟩)
    else Comp.pure (.inl current.best)

theorem registerMinimumStep_progress {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (upper : ℕ) (hupper : upper ≤ slots)
    (current next : RegisterMinimumCursor upper k)
    (step : (registerMinimumStep columns upper hupper current).val = .inr next) :
    upper - next.cursor < upper - current.cursor := by
  by_cases before : current.cursor < upper
  · simp only [registerMinimumStep, Comp.bindCertified_val, Comp.branchValue_val,
      Comp.wordLt_val, decide_eq_true before, dite_true, Comp.bind_val', Comp.invoke_val,
      Comp.pure_val] at step
    have changed := congrArg
      (fun result : RegisterKeyEntry k ⊕ RegisterMinimumCursor upper k =>
        match result with | .inl _ => 0 | .inr state => state.cursor) step
    change (Comp.wordAdd current.cursor 1).val = next.cursor at changed
    have eq : next.cursor = current.cursor + 1 := changed.symm.trans (Comp.wordAdd_val _ _)
    omega
  · simp only [registerMinimumStep, Comp.bindCertified_val, Comp.branchValue_val,
      Comp.wordLt_val, decide_eq_false before, Bool.false_eq_true, dite_false,
      Comp.pure_val, reduceCtorEq] at step

theorem registerMinimumStep_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (upper : ℕ) (hupper : upper ≤ slots)
    (current : RegisterMinimumCursor upper k) :
    (registerMinimumStep columns upper hupper current).cost ≤ 49 := by
  simp only [registerMinimumStep, Comp.bindCertified_cost, Comp.wordLt_cost,
    Comp.branchValue_cost, Comp.branchValue_val]
  split_ifs with active
  · have hc : current.cursor < upper := of_decide_eq_true active
    have hi : current.cursor < slots := lt_of_lt_of_le hc hupper
    simp only [Comp.bind_cost', Comp.invoke_cost, Comp.bindCertified_cost,
      Comp.wordAdd_cost, Comp.pure_cost]
    have hr := RegisterKeyColumns.read_cost columns
      ⟨current.cursor, hi⟩
    have hm := RegisterKeyEntry.compMin_cost current.best
      (Comp.invoke fun _ => columns.read ⟨current.cursor, hi⟩).val
    omega
  · simp only [Comp.pure_cost]
    omega

theorem registerMinimumStep_done_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (upper : ℕ) (hupper : upper ≤ slots)
    (current : RegisterMinimumCursor upper k) (result : RegisterKeyEntry k)
    (done : (registerMinimumStep columns upper hupper current).val = .inl result) :
    (registerMinimumStep columns upper hupper current).cost = 2 := by
  by_cases before : current.cursor < upper
  · simp only [registerMinimumStep, Comp.bindCertified_val, Comp.branchValue_val,
      Comp.wordLt_val, decide_eq_true before, dite_true, Comp.bind_val', Comp.invoke_val,
      Comp.pure_val, reduceCtorEq] at done
  · simp only [registerMinimumStep, Comp.bindCertified_cost, Comp.branchValue_val,
      Comp.wordLt_val, decide_eq_false before, Bool.false_eq_true, dite_false,
      Comp.wordLt_cost, Comp.branchValue_cost, Comp.pure_cost]

private theorem registerWhile_cost {α β : Type} (step : α → Comp (β ⊕ α))
    (measure : α → ℕ) (progress : ∀ a b, (step a).val = .inr b → measure b < measure a)
    (iteration : ∀ a, (step a).cost ≤ 49)
    (final : ∀ a result, (step a).val = .inl result → (step a).cost ≤ 2) (state : α) :
    (Comp.whileWF step measure progress state).cost ≤ 52 * measure state + 4 := by
  rw [Comp.whileWF]
  cases outcome : (step state).val with
  | inl result =>
    have hlast := final state result outcome
    simp only [Comp.cost] at hlast
    simp only [Comp.emit_val, outcome, Comp.cost, Comp.emit, List.length_append,
      List.length_cons, List.length_nil]
    omega
  | inr next =>
    have hnext := progress state next outcome
    have ih := registerWhile_cost step measure progress iteration final next
    have hbody := iteration state
    simp only [Comp.cost] at ih hbody
    simp only [Comp.emit_val, outcome, Comp.cost, Comp.emit, List.length_append,
      List.length_cons, List.length_nil]
    omega
termination_by measure state
decreasing_by exact progress state next outcome

noncomputable def scanRegisterRange {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (lower : Fin slots) (upper : ℕ)
    (nonempty : lower.val < upper) (bounded : upper ≤ slots) : Comp (RegisterKeyEntry k) :=
  Comp.bind (Comp.invoke fun _ => columns.read lower) fun first =>
  (Comp.wordAdd lower.val 1).bindCertified fun start hstart =>
    let initial : RegisterMinimumCursor upper k :=
      ⟨start, by rw [hstart, Comp.wordAdd_val]; omega, first⟩
    Comp.invoke fun _ => Comp.whileWF (registerMinimumStep columns upper bounded)
      (fun state => upper - state.cursor)
      (registerMinimumStep_progress columns upper bounded) initial

theorem scanRegisterRange_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (lower : Fin slots) (upper : ℕ)
    (nonempty : lower.val < upper) (bounded : upper ≤ slots) :
    (scanRegisterRange columns lower upper nonempty bounded).cost ≤ 52 * (upper - lower.val) := by
  have hr := RegisterKeyColumns.read_cost columns lower
  unfold scanRegisterRange
  simp only [Comp.bind_cost', Comp.invoke_cost, Comp.bindCertified_cost, Comp.wordAdd_cost]
  have hw := registerWhile_cost (registerMinimumStep columns upper bounded)
    (fun state => upper - state.cursor) (registerMinimumStep_progress columns upper bounded)
    (registerMinimumStep_cost columns upper bounded)
    (fun state result done => (registerMinimumStep_done_cost columns upper bounded state result done).le)
    (RegisterMinimumCursor.mk (Comp.wordAdd lower.val 1).val
      (by rw [Comp.wordAdd_val]; omega) (Comp.invoke fun _ => columns.read lower).val)
  have hrest := hw.trans (show
      52 * (upper - (Comp.wordAdd lower.val 1).val) + 4 ≤
        52 * (upper - lower.val - 1) + 4 by
    rw [Comp.wordAdd_val]
    omega)
  omega

end SSSP.Primitives
