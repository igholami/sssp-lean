import SSSP.Primitives.RegisterRangeMinimum

/-! Correctness of the actual registered scan. The mathematical order and
interval predicate below are erased specifications; the implementation scans
and compares scalar key columns. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

private def ScannedMinimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (lower upper : ℕ)
    (best : RegisterKeyEntry k) : Prop :=
  (∃ i : Fin slots, lower ≤ i.val ∧ i.val < upper ∧ best.denote = (columns.entry i).denote) ∧
  ∀ i : Fin slots, lower ≤ i.val → i.val < upper → best.denote ≤ (columns.entry i).denote

private theorem scannedMinimum_extend {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (lower cursor : ℕ)
    (best : RegisterKeyEntry k) (hlower : lower ≤ cursor) (hcursor : cursor < slots)
    (invariant : ScannedMinimum columns lower cursor best) :
    ScannedMinimum columns lower (cursor+1)
      (RegisterKeyEntry.compMin best (columns.read ⟨cursor,hcursor⟩).val).val := by
  have hm : (RegisterKeyEntry.compMin best (columns.read ⟨cursor,hcursor⟩).val).val.denote =
      min best.denote (columns.entry ⟨cursor,hcursor⟩).denote := by
    rw [RegisterKeyEntry.compMin_val,RegisterKeyColumns.read_val]
  constructor
  · by_cases chosen : best.denote ≤ (columns.entry ⟨cursor,hcursor⟩).denote
    · obtain ⟨i,hil,hic,hi⟩ := invariant.1
      exact ⟨i,hil,by omega,hm.trans ((min_eq_left chosen).trans hi)⟩
    · exact ⟨⟨cursor,hcursor⟩,hlower,Nat.lt_succ_self cursor,hm.trans (min_eq_right (le_of_not_ge chosen))⟩
  · intro i hil hiu
    rw [hm]
    by_cases he : i.val = cursor
    · have hie : i = ⟨cursor,hcursor⟩ := Fin.ext he
      subst i
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (invariant.2 i hil (by omega))

private theorem registerMinimumWhile_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (lower upper : ℕ)
    (bounded : upper ≤ slots) (current : RegisterMinimumCursor upper k)
    (nonempty : lower < current.cursor)
    (invariant : ScannedMinimum columns lower current.cursor current.best) :
    ScannedMinimum columns lower upper
      (Comp.whileWF (registerMinimumStep columns upper bounded)
        (fun state => upper-state.cursor) (registerMinimumStep_progress columns upper bounded) current).val := by
  by_cases active : current.cursor < upper
  · have hc : current.cursor < slots := lt_of_lt_of_le active bounded
    have extended := scannedMinimum_extend columns lower current.cursor current.best
      (by omega) hc invariant
    let next : RegisterMinimumCursor upper k :=
      ⟨current.cursor+1, by omega,
        (RegisterKeyEntry.compMin current.best (columns.read ⟨current.cursor,hc⟩).val).val⟩
    have step : (registerMinimumStep columns upper bounded current).val = .inr next := by
      simp only [registerMinimumStep,Comp.bindCertified_val,Comp.branchValue_val,
        Comp.wordLt_val,decide_eq_true active,dite_true,Comp.bind_val',Comp.invoke_val,
        Comp.wordAdd_val,Comp.pure_val,next]
    have ih := registerMinimumWhile_correct columns lower upper bounded next
      (by change lower < current.cursor+1;omega) extended
    rw [Comp.whileWF]
    simp only [Comp.emit_val]
    split
    · rename_i result outcome
      simp only [step,reduceCtorEq] at outcome
    · rename_i state outcome
      have hs : state = next := Sum.inr.inj (outcome.symm.trans step)
      subst state
      exact ih
  · have he : current.cursor = upper := by have := current.cursor_le;omega
    have step : (registerMinimumStep columns upper bounded current).val = .inl current.best := by
      simp only [registerMinimumStep,Comp.bindCertified_val,Comp.branchValue_val,
        Comp.wordLt_val,decide_eq_false active,Bool.false_eq_true,dite_false,Comp.pure_val]
    rw [Comp.whileWF]
    simp only [Comp.emit_val]
    split
    · rename_i result outcome
      have hs : result = current.best := Sum.inl.inj (outcome.symm.trans step)
      subst result
      simpa only [he] using invariant
    · rename_i state outcome
      simp only [step,reduceCtorEq] at outcome
termination_by upper-current.cursor
decreasing_by omega

/-- The returned registered key is an actual interval member and is no greater
than every key in the requested nonempty interval. -/
theorem scanRegisterRange_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (lower : Fin slots) (upper : ℕ)
    (nonempty : lower.val < upper) (bounded : upper ≤ slots) :
    (∃ i : Fin slots, lower.val ≤ i.val ∧ i.val < upper ∧
      (scanRegisterRange columns lower upper nonempty bounded).val.denote = (columns.entry i).denote) ∧
    ∀ i : Fin slots, lower.val ≤ i.val → i.val < upper →
      (scanRegisterRange columns lower upper nonempty bounded).val.denote ≤ (columns.entry i).denote := by
  have first : ScannedMinimum columns lower.val (lower.val+1) (columns.read lower).val := by
    rw [RegisterKeyColumns.read_val]
    exact ⟨⟨lower,le_rfl,by omega,rfl⟩,fun i hil hiu => by
      have he : i=lower := Fin.ext (by omega)
      subst i
      exact le_rfl⟩
  have result := registerMinimumWhile_correct columns lower.val upper bounded
    ⟨lower.val+1,by omega,(columns.read lower).val⟩ (by change lower.val < lower.val+1;omega) first
  simpa only [ScannedMinimum,scanRegisterRange,Comp.bind_val',Comp.invoke_val,Comp.bindCertified_val,
    Comp.wordAdd_val] using result

end SSSP.Primitives
