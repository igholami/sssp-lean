import SSSP.Primitives.RegisterDyadicOperations

/-! Indexed scalar-handle range writes used when a split exposes a new dyadic
node. Only its member positions are reassigned; there is no function-update
callback or bulk one-operation fill. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def fillSFMHandleRange {capacity length limit : ℕ}
    {live : List (ScalarSpan capacity)} (column : SFMHandleColumn capacity length limit live)
    (cursor remaining : ℕ) (value : Fin limit) (bounded : cursor+remaining ≤ length) :
    Comp (SFMHandleColumn capacity length limit live) :=
  (Comp.wordZeroGuard remaining).bindCertified fun guard hguard =>
    if stop : guard.val=true then Comp.pure column else
      have positive : 0<remaining := by
        have hn : remaining ≠ 0 := by
          intro hz
          exact stop (by rw [hguard];simp only [Comp.wordZeroGuard_val,hz,decide_true])
        omega
      let i : Fin length := ⟨cursor,by omega⟩
      Comp.bind (Comp.invoke fun _ => column.write i value) fun stored =>
      (Comp.wordAdd cursor 1).bindCertified fun next hnext =>
      (Comp.wordSub remaining 1).bindCertified fun left hleft =>
        Comp.invoke fun _ => fillSFMHandleRange stored next left value
          (by rw [hnext,hleft,Comp.wordAdd_val,Comp.wordSub_val];omega)
termination_by remaining
decreasing_by rw [hleft,Comp.wordSub_val];omega

theorem fillSFMHandleRange_cost {capacity length limit : ℕ}
    {live : List (ScalarSpan capacity)} (column : SFMHandleColumn capacity length limit live)
    (cursor remaining : ℕ) (value : Fin limit) (bounded : cursor+remaining ≤ length) :
    (fillSFMHandleRange column cursor remaining value bounded).cost=10*remaining+2 := by
  rw [fillSFMHandleRange]
  simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_cost]
  split_ifs with stop
  · have hz : remaining=0 := of_decide_eq_true stop
    simp only [Comp.pure_cost,hz]
  · have positive : 0<remaining := by
      have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
      omega
    simp only [Comp.bind_cost',Comp.invoke_cost,SFMHandleColumn.write_cost,
      Comp.bindCertified_cost,Comp.wordAdd_cost,Comp.wordSub_cost]
    rw [fillSFMHandleRange_cost]
    simp only [Comp.wordSub_val]
    omega
termination_by remaining
decreasing_by simp only [Comp.wordSub_val];omega

theorem fillSFMHandleRange_span {capacity length limit : ℕ}
    {live : List (ScalarSpan capacity)} (column : SFMHandleColumn capacity length limit live)
    (cursor remaining : ℕ) (value : Fin limit) (bounded : cursor+remaining ≤ length) :
    (fillSFMHandleRange column cursor remaining value bounded).val.table.span=column.table.span := by
  rw [fillSFMHandleRange]
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val]
  split_ifs with stop
  · rfl
  · simp only [Comp.bind_val',Comp.bindCertified_val,Comp.invoke_val]
    rw [fillSFMHandleRange_span,SFMHandleColumn.write_span]
termination_by remaining
decreasing_by
  simp only [Comp.wordSub_val]
  have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
  omega

/-- Every changed owner cell is written by the counted range loop; every
other cell retains its previous handle. -/
theorem fillSFMHandleRange_view {capacity length limit : ℕ}
    {live : List (ScalarSpan capacity)} (column : SFMHandleColumn capacity length limit live)
    (cursor remaining : ℕ) (value : Fin limit) (bounded : cursor+remaining ≤ length)
    (j : Fin length) :
    (fillSFMHandleRange column cursor remaining value bounded).val.view j =
      if cursor≤j.val ∧ j.val<cursor+remaining then value else column.view j := by
  induction remaining generalizing column cursor with
  | zero =>
    rw [fillSFMHandleRange]
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,decide_true,dite_true,Comp.pure_val,
      Nat.add_zero,not_lt_of_ge,not_and_self,ite_false]
    split_ifs <;> first | rfl | omega
  | succ remaining ih =>
    rw [fillSFMHandleRange]
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,Nat.succ_ne_zero,
      decide_false,Bool.false_eq_true,dite_false]
    let i : Fin length := ⟨cursor,by omega⟩
    have nextBound : cursor+1+remaining≤length := by omega
    change (fillSFMHandleRange (column.write i value).val (cursor+1) remaining value nextBound).val.view j = _
    rw [ih]
    by_cases same : i=j
    · subst j
      rw [SFMHandleColumn.write_same]
      simp only [i,Fin.val_mk]
      split_ifs <;> first | rfl | omega
    · rw [SFMHandleColumn.write_other column i j value same]
      split_ifs <;> first | rfl | have hn : cursor≠j.val := fun he=>same (Fin.ext he);omega

end SSSP.Primitives
