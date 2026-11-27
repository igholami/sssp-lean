import SSSP.Primitives.RetainedMSTPassState

/-! Actual selection append and selected-edge bit update. The current prefix
and flag column escape; all former versions remain erased proof observations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedMSTPassState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}

@[inline] def select (state : RetainedMSTPassState Q live) (edge : Fin Q.H.m)
    (room : state.selected.written<Q.H.m) : Comp (RetainedMSTPassState Q live) :=by
  let appended:=appendRetainedScalarPrefix state.selected state.selected_owned edge.val room
  let marked:=writeRetainedScalar state.flags state.flags_owned edge true
  refine ⟨{state with
    selected:=appended.val
    flags:=marked.val
    selected_owned:=appendRetainedScalarPrefix_owned state.selected state.selected_owned edge.val room
    flags_owned:=writeRetainedScalar_owned state.flags state.flags_owned edge true
    selected_valid:=?_},appended.trace++marked.trace⟩
  intro i written
  simp only [appended,appendRetainedScalarPrefix_written] at written
  simp only [appended,appendRetainedScalarPrefix_cells,Array.getElem_set]
  split_ifs with atEnd
  · exact edge.isLt
  · exact state.selected_valid i (by omega)

@[simp] theorem select_cost (state : RetainedMSTPassState Q live) (edge : Fin Q.H.m)
    (room : state.selected.written<Q.H.m) : (state.select edge room).cost=9 :=by
  unfold select
  simp only [Comp.cost,List.length_append]
  change (appendRetainedScalarPrefix state.selected state.selected_owned edge.val room).cost+
    (writeRetainedScalar state.flags state.flags_owned edge true).cost=9
  rw [appendRetainedScalarPrefix_cost,writeRetainedScalar_cost]

@[simp] theorem select_written (state : RetainedMSTPassState Q live) (edge : Fin Q.H.m)
    (room : state.selected.written<Q.H.m) :
    (state.select edge room).val.selected.written=state.selected.written+1 :=
  appendRetainedScalarPrefix_written state.selected state.selected_owned edge.val room

@[simp] theorem select_flag (state : RetainedMSTPassState Q live) (edge query : Fin Q.H.m)
    (room : state.selected.written<Q.H.m) :
    (state.select edge room).val.flags.cells[query.val]'
      (by rw [(state.select edge room).val.flags.size_eq];exact query.isLt)=
      if edge=query then true else state.flags.cells[query.val]'(by rw [state.flags.size_eq];exact query.isLt) :=
  writeRetainedScalar_at state.flags state.flags_owned edge query true

@[simp] theorem select_visited (state : RetainedMSTPassState Q live) (edge : Fin Q.H.m)
    (room : state.selected.written<Q.H.m) : (state.select edge room).val.visited=state.visited :=rfl
end SSSP.Primitives.RetainedMSTPassState
