import SSSP.Primitives.RetainedMSTPassStorage
import SSSP.Primitives.RetainedPrefixValues

/-! Mutable pass columns. Only their current versions are retained; logical
selection lists and owner maps occur exclusively in analysis lemmas. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedMSTPassState {capacity : ℕ} {G : Multigraph} (Q : QuotientGraph G)
    (live : List (ScalarSpan capacity)) where
  visited : RetainedScalarArray capacity ℕ Q.H.n
  flags : RetainedScalarArray capacity Bool Q.H.m
  selected : RetainedScalarPrefix capacity ℕ Q.H.m
  visited_owned : ScalarArrayOwnership live visited
  flags_owned : ScalarArrayOwnership live flags
  selected_owned : ScalarPrefixOwnership live selected
  owner_le : ∀vertex : Fin Q.H.n,visited.cells[vertex.val]'(by rw [visited.size_eq];exact vertex.isLt)≤Q.H.n
  selected_valid : ∀i : Fin Q.H.m,i.val<selected.written→
    selected.cells[i.val]'(by rw [selected.size_eq];exact i.isLt)<Q.H.m

namespace RetainedMSTPassState
variable {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}

@[inline] def readOwner (state : RetainedMSTPassState Q live) (vertex : Fin Q.H.n) : Comp ℕ :=
  readRetainedScalar state.visited state.visited_owned vertex
@[simp] theorem readOwner_cost (state : RetainedMSTPassState Q live) (vertex : Fin Q.H.n) :
    (state.readOwner vertex).cost=4 :=readRetainedScalar_cost ..

@[inline] def mark (state : RetainedMSTPassState Q live) (vertex : Fin Q.H.n)
    (code : ℕ) (fits : code≤Q.H.n) : Comp (RetainedMSTPassState Q live) :=by
  let written:=writeRetainedScalar state.visited state.visited_owned vertex code
  refine ⟨{state with
    visited:=written.val
    visited_owned:=writeRetainedScalar_owned state.visited state.visited_owned vertex code
    owner_le:=?_},written.trace⟩
  intro node
  rw [writeRetainedScalar_at]
  split_ifs
  · exact fits
  · exact state.owner_le node

@[simp] theorem mark_cost (state : RetainedMSTPassState Q live) (vertex : Fin Q.H.n)
    (code : ℕ) (fits : code≤Q.H.n) : (state.mark vertex code fits).cost=4 :=
  writeRetainedScalar_cost state.visited state.visited_owned vertex code

@[inline] def readSelected (state : RetainedMSTPassState Q live) (i : Fin state.selected.written) :
    Comp (Fin Q.H.m) :=by
  let index : Fin Q.H.m:=⟨i.val,lt_of_lt_of_le i.isLt state.selected.written_le⟩
  let run:=readRetainedScalarPrefix state.selected state.selected_owned index i.isLt
  have inside : run.val<Q.H.m :=by
    rw [readRetainedScalarPrefix_val]
    exact state.selected_valid index i.isLt
  exact ⟨⟨run.val,inside⟩,run.trace⟩

@[simp] theorem readSelected_cost (state : RetainedMSTPassState Q live) (i : Fin state.selected.written) :
    (state.readSelected i).cost=4 :=
  readRetainedScalarPrefix_cost state.selected state.selected_owned
    ⟨i.val,lt_of_lt_of_le i.isLt state.selected.written_le⟩ i.isLt
end RetainedMSTPassState
end SSSP.Primitives
