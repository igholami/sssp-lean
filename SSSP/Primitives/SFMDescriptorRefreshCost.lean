import SSSP.Primitives.SFMDescriptorRefreshSuccess
import SSSP.Primitives.SFMDescriptorNodeRefreshCost

/-! Sum of actual exposed-node scan widths. This proof-only charging measure
observes retained routing and descriptor words; execution never constructs it. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

noncomputable def exposedDescriptorWidth {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper j : ℕ) : ℕ :=
  if readable : j<state.arena.contents.table.written then
    let node := descriptorNodeAt state j readable
    if clipLower≤(state.layout.lower.view node).val ∧ (state.layout.upper.view node).val≤clipUpper
    then (state.layout.upper.view node).val-(state.layout.lower.view node).val else 0
  else 0

noncomputable def descriptorRefreshWork {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor : ℕ) : ℕ → ℕ
  | 0 => 0
  | count+1 => exposedDescriptorWidth state clipLower clipUpper cursor+
      descriptorRefreshWork state clipLower clipUpper (cursor+1) count

theorem NodeColumnsUpdate.refreshWork {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after)
    (clipLower clipUpper cursor count : ℕ) :
    descriptorRefreshWork after clipLower clipUpper cursor count=
      descriptorRefreshWork before clipLower clipUpper cursor count := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  induction count generalizing cursor with
  | zero => rfl
  | succ count ih =>
    simp only [descriptorRefreshWork,ih]
    rfl

theorem refreshDescriptorNodes_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor count : ℕ)
    (bounded : cursor+count≤state.arena.contents.table.written)
    (valid : DescriptorRangeValid state cursor count bounded) :
    (state.refreshDescriptorNodes clipLower clipUpper cursor count bounded).cost≤
      70*count+62*descriptorRefreshWork state clipLower clipUpper cursor count+2 := by
  induction count generalizing state cursor with
  | zero =>
    rw [refreshDescriptorNodes]
    simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost,
      decide_true,dite_true,Comp.pure_cost,descriptorRefreshWork,Nat.mul_zero,Nat.add_zero]
    exact le_rfl
  | succ count ih =>
    have readable : cursor<state.arena.contents.table.written := by omega
    let node := descriptorNodeAt state cursor readable
    have geometry := valid cursor le_rfl (by omega)
    obtain ⟨next,stepRun,frame⟩ := state.refreshDescriptorNode_success node clipLower clipUpper geometry.1 geometry.2
    have tailBound : cursor+1+count≤next.val.arena.contents.table.written := by rw [next.property];omega
    have tailValid : DescriptorRangeValid next.val (cursor+1) count tailBound := by
      apply frame.rangeValid (cursor+1) count (by omega) tailBound
      intro j hj hu
      exact valid j (by omega) (by omega)
    have tailBudget := ih next.val (cursor+1) tailBound tailValid
    rw [frame.refreshWork] at tailBudget
    have stepBudget : (state.refreshDescriptorNode node clipLower clipUpper).cost≤
        58+62*exposedDescriptorWidth state clipLower clipUpper cursor := by
      simpa only [exposedDescriptorWidth,dif_pos readable] using
        state.refreshDescriptorNode_cost node clipLower clipUpper geometry.1 geometry.2
    rw [refreshDescriptorNodes]
    simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost,
      Nat.succ_ne_zero,decide_false,Bool.false_eq_true,dite_false,Comp.bind_cost',
      Comp.invoke_cost,Comp.invoke_val,SFMNodePrefixColumn.read_cost,
      Comp.branchValue_cost,Comp.branchValue_val]
    change 2+(5+((state.refreshDescriptorNode node clipLower clipUpper).cost+
      (1+(match (state.refreshDescriptorNode node clipLower clipUpper).val with
        | none => Comp.pure none
        | some result => (Comp.wordAdd cursor 1).bindCertified fun next hnext =>
            (Comp.wordSub (count+1) 1).bindCertified fun left hleft =>
              Comp.invoke fun _=>refreshDescriptorNodes result.val clipLower clipUpper next left (by
                rw [hnext,hleft,Comp.wordAdd_val,Comp.wordSub_val,result.property];omega)).cost)))≤_
    rw [stepRun]
    simp only [Comp.bindCertified_cost,Comp.wordAdd_cost,Comp.wordSub_cost,
      Comp.wordAdd_val,Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_cost,descriptorRefreshWork]
    omega

end RegisterDyadicState
end SSSP.Primitives
