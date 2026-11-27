import SSSP.Primitives.RetainedGroupBoundaryScan

/-! Small value equations for maximal-run proofs. These expose only scalar
updates and word flags; they do not unfold any allocation or sorting stage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

@[simp] theorem updateGroupBoundary_same_group {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) :
    (updateGroupBoundary columns cursor hc group hg true).val.group=group :=rfl

@[simp] theorem updateGroupBoundary_same_starts {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) :
    (updateGroupBoundary columns cursor hc group hg true).val.columns.starts.cells=columns.starts.cells :=rfl

@[simp] theorem updateGroupBoundary_same_ends {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) :
    (updateGroupBoundary columns cursor hc group hg true).val.columns.ends.cells=columns.ends.cells :=rfl

@[simp] theorem updateGroupBoundary_new_group {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) :
    (updateGroupBoundary columns cursor hc group hg false).val.group.val=group.val+1 :=rfl

@[simp] theorem updateGroupBoundary_new_starts {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) :
    (updateGroupBoundary columns cursor hc group hg false).val.columns.starts.cells=
      columns.starts.cells.set (group.val+1) cursor (by rw [columns.starts.size_eq];omega) :=by
  unfold updateGroupBoundary
  simp only [Comp.emit_val,Bool.false_eq_true,↓reduceDIte,writeRetainedScalar_cells]

@[simp] theorem updateGroupBoundary_new_ends {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) :
    (updateGroupBoundary columns cursor hc group hg false).val.columns.ends.cells=
      columns.ends.cells.set group.val cursor (by rw [columns.ends.size_eq];exact group.isLt) :=by
  unfold updateGroupBoundary
  simp only [Comp.emit_val,Bool.false_eq_true,↓reduceDIte,writeRetainedScalar_cells]

end SSSP.Primitives
