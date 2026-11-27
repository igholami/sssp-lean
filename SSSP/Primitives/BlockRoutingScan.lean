import SSSP.Primitives.BlockRoutingColumns

/-! The block-routing scan uses loaded scalar counters and the retained width
word. Quotients/remainders occur only in erased invariants. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure BlockRoutingScanState (capacity n B : ℕ) (live : List (ScalarSpan capacity)) where
  columns : BlockRoutingColumns capacity n live
  width : ℕ
  width_eq : width=B
  block : ℕ
  offset : ℕ
  start : ℕ
  offset_lt : offset<B
  position_eq : columns.used=block*B+offset
  start_eq : start=block*B
  entries : ∀i : Fin n,i.val<columns.used→columns.row i=(i.val/B,i.val%B,(i.val/B)*B)

namespace BlockRoutingScanState
variable {capacity n B : ℕ} {live : List (ScalarSpan capacity)}

theorem appended_entries (state : BlockRoutingScanState capacity n B live) (room : state.columns.used<n)
    (i : Fin n) (written : i.val<(state.columns.append state.block state.offset state.start room).val.used) :
    (state.columns.append state.block state.offset state.start room).val.row i=(i.val/B,i.val%B,(i.val/B)*B) :=by
  rw [BlockRoutingColumns.append_used] at written
  by_cases old : i.val<state.columns.used
  · rw [BlockRoutingColumns.append_previous _ _ _ _ room i old]
    exact state.entries i old
  · have same : i=⟨state.columns.used,room⟩ :=Fin.ext (show i.val=state.columns.used by omega)
    rw [same,BlockRoutingColumns.append_row]
    exact blockRoutingEntry_eq B state.block state.offset state.start state.columns.used
      (by have h:=state.offset_lt;omega) state.position_eq state.offset_lt state.start_eq

@[inline] noncomputable def advance (state : BlockRoutingScanState capacity n B live)
    (room : state.columns.used<n) : Comp (BlockRoutingScanState capacity n B live) :=by
  let rows:=state.columns.append state.block state.offset state.start room
  let offset:=Comp.wordAdd state.offset 1
  let full:=Comp.wordEq offset.val state.width
  let selected:=Comp.branchValue full.val
  if stopped : selected.val=true then
    have boundary : state.offset+1=B :=by
      have h : offset.val=state.width :=of_decide_eq_true (by simpa only [selected,full,Comp.branchValue_val,Comp.wordEq_val] using stopped)
      simpa only [offset,Comp.wordAdd_val,state.width_eq] using h
    let block:=Comp.wordAdd state.block 1
    let start:=Comp.wordAdd state.start state.width
    let reset:=Comp.wordAdd 0 0
    let result : BlockRoutingScanState capacity n B live := {
      columns:=rows.val
      width:=state.width
      width_eq:=state.width_eq
      block:=block.val
      offset:=reset.val
      start:=start.val
      offset_lt:=by change 0<B;have h:=state.offset_lt;omega
      position_eq:=by
        simp only [rows,BlockRoutingColumns.append_used,block,reset,Comp.wordAdd_val,Nat.zero_add,Nat.add_mul,Nat.one_mul]
        have h:=state.position_eq
        omega
      start_eq:=by
        simp only [start,block,Comp.wordAdd_val,state.width_eq,Nat.add_mul,Nat.one_mul]
        exact congrArg (fun a=>a+B) state.start_eq
      entries:=appended_entries state room }
    exact ⟨result,rows.trace++offset.trace++full.trace++selected.trace++block.trace++start.trace++reset.trace⟩
  else
    have boundary : state.offset+1≠B :=by
      intro same
      apply stopped
      simp only [selected,full,offset,Comp.branchValue_val,Comp.wordEq_val,Comp.wordAdd_val,state.width_eq,same,decide_true]
    let result : BlockRoutingScanState capacity n B live := {
      columns:=rows.val
      width:=state.width
      width_eq:=state.width_eq
      block:=state.block
      offset:=offset.val
      start:=state.start
      offset_lt:=by change state.offset+1<B;have h:=state.offset_lt;omega
      position_eq:=by
        simp only [rows,BlockRoutingColumns.append_used,offset,Comp.wordAdd_val]
        have h:=state.position_eq
        omega
      start_eq:=state.start_eq
      entries:=appended_entries state room }
    exact ⟨result,rows.trace++offset.trace++full.trace++selected.trace⟩

@[simp] theorem advance_used (state : BlockRoutingScanState capacity n B live)
    (room : state.columns.used<n) : (advance state room).val.columns.used=state.columns.used+1 :=by
  unfold advance
  dsimp only
  split_ifs <;> simp only [BlockRoutingColumns.append_used]

theorem advance_spans (state : BlockRoutingScanState capacity n B live) (room : state.columns.used<n) :
    (advance state room).val.columns.ids.span=state.columns.ids.span ∧
    (advance state room).val.columns.offsets.span=state.columns.offsets.span ∧
    (advance state room).val.columns.starts.span=state.columns.starts.span :=by
  unfold advance
  dsimp only
  split_ifs <;> exact state.columns.append_spans _ _ _ room

theorem advance_cost (state : BlockRoutingScanState capacity n B live)
    (room : state.columns.used<n) : (advance state room).cost≤21 :=by
  unfold advance
  dsimp only
  split_ifs <;> simp only [Comp.cost,List.length_append]
  all_goals
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,BlockRoutingColumns.append_cost,Comp.wordAdd_cost,Comp.wordEq_cost,Comp.branchValue_cost]
    omega

theorem advance_progress (state : BlockRoutingScanState capacity n B live) (room : state.columns.used<n) :
    n-(advance state room).val.columns.used<n-state.columns.used :=by rw [advance_used];omega
end BlockRoutingScanState
end SSSP.Primitives
