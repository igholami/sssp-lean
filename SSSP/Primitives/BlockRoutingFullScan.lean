import SSSP.Primitives.BlockRoutingScan

/-! Full forward scan. Its only recursive state is the current register bundle
and the three mutable columns; earlier table versions are proof intermediates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace BlockRoutingScanState
variable {capacity n B : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def scan (state : BlockRoutingScanState capacity n B live) :
    Comp {result : BlockRoutingScanState capacity n B live // result.columns.used=n} :=by
  let test:=Comp.wordEq state.columns.ids.written state.columns.ids.span.length
  let branch:=Comp.branchValue test.val
  if stopped : branch.val=true then
    have full : state.columns.used=n :=by
      have h:=of_decide_eq_true (show decide (state.columns.ids.written=state.columns.ids.span.length)=true from stopped)
      simpa only [state.columns.ids.span_length_eq] using h
    exact ⟨⟨state,full⟩,test.trace++branch.trace⟩
  else
    have room : state.columns.used<n :=by
      have different : state.columns.used≠n :=by
        intro same
        apply stopped
        change decide (state.columns.ids.written=state.columns.ids.span.length)=true
        rw [state.columns.ids.span_length_eq]
        exact decide_eq_true same
      have h:=state.columns.ids.written_le
      change state.columns.used≤n at h
      omega
    let step:=advance state room
    let call:=Comp.emit .call ()
    let rest:=scan step.val
    exact ⟨rest.val,test.trace++branch.trace++step.trace++call.trace++rest.trace⟩
termination_by n-state.columns.used
decreasing_by exact advance_progress state room

theorem scan_cost (state : BlockRoutingScanState capacity n B live) :
    (scan state).cost≤24*(n-state.columns.used)+2 :=by
  rw [scan]
  dsimp only
  split_ifs with stopped
  · simp only [Comp.cost,List.length_append]
    change 1+1≤_
    omega
  · have room : state.columns.used<n :=by
      have different : state.columns.used≠n :=by
        intro same
        apply stopped
        change decide (state.columns.ids.written=state.columns.ids.span.length)=true
        rw [state.columns.ids.span_length_eq]
        exact decide_eq_true same
      have h:=state.columns.ids.written_le
      change state.columns.used≤n at h
      omega
    have rest:=scan_cost (advance state room).val
    have step:=advance_cost state room
    have progress:=advance_used state room
    simp only [Comp.cost,List.length_append]
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,Comp.wordEq_cost,Comp.branchValue_cost,Comp.emit_cost]
    omega
termination_by n-state.columns.used
decreasing_by exact advance_progress state room

theorem scan_spans (state : BlockRoutingScanState capacity n B live) :
    (scan state).val.val.columns.ids.span=state.columns.ids.span ∧
    (scan state).val.val.columns.offsets.span=state.columns.offsets.span ∧
    (scan state).val.val.columns.starts.span=state.columns.starts.span :=by
  rw [scan]
  dsimp only
  split_ifs with stopped
  · exact ⟨rfl,rfl,rfl⟩
  · have room : state.columns.used<n :=by
      have different : state.columns.used≠n :=by
        intro same
        apply stopped
        change decide (state.columns.ids.written=state.columns.ids.span.length)=true
        rw [state.columns.ids.span_length_eq]
        exact decide_eq_true same
      have h:=state.columns.ids.written_le
      change state.columns.used≤n at h
      omega
    have rest:=scan_spans (advance state room).val
    have step:=advance_spans state room
    exact ⟨rest.1.trans step.1,rest.2.1.trans step.2.1,rest.2.2.trans step.2.2⟩
termination_by n-state.columns.used
decreasing_by exact advance_progress state room

@[inline] def finishCount (state : BlockRoutingScanState capacity n B live) : Comp ℕ :=
  Comp.bind (Comp.wordEq state.offset 0) fun zero=>
  Comp.bind (Comp.branchValue zero) fun branch=>
  if branch then Comp.wordAdd state.block 0 else Comp.wordAdd state.block 1

theorem finishCount_cost (state : BlockRoutingScanState capacity n B live) :
    (finishCount state).cost=3 :=by
  unfold finishCount
  simp only [Comp.bind_cost',Comp.wordEq_cost,Comp.branchValue_cost]
  split <;> simp only [Comp.wordAdd_cost]

theorem finishCount_val (state : BlockRoutingScanState capacity n B live) :
    (finishCount state).val=(state.columns.used+B-1)/B :=by
  have eq:=blockRoutingCeil_eq B state.block state.offset state.columns.used
    (by have h:=state.offset_lt;omega) state.position_eq state.offset_lt
  rw [←eq]
  unfold finishCount
  simp only [Comp.bind_val',Comp.wordEq_val,Comp.branchValue_val]
  split_ifs <;> simp_all

end BlockRoutingScanState
end SSSP.Primitives
