import SSSP.Primitives.RetainedGroupBoundaryScan

/-! A proof-only contiguous partition certificate for actual retained boundary
cells. This is an output specification, not an operation-count hypothesis. -/
set_option autoImplicit false
namespace SSSP.Primitives

structure GroupRangePartition {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (count : ℕ) : Prop where
  count_le : count≤n
  empty : count=0→n=0
  valid : ∀g : Fin n,g.val<count→
    columns.starts.cells[g.val]'(by rw [columns.starts.size_eq];exact g.isLt)≤
    columns.ends.cells[g.val]'(by rw [columns.ends.size_eq];exact g.isLt) ∧
    columns.ends.cells[g.val]'(by rw [columns.ends.size_eq];exact g.isLt)≤n
  first : ∀positive : 0<count,
    columns.starts.cells[0]'(by rw [columns.starts.size_eq];omega)=0
  adjacent : ∀g : Fin n,∀next : g.val+1<count,
    columns.ends.cells[g.val]'(by rw [columns.ends.size_eq];exact g.isLt)=
    columns.starts.cells[g.val+1]'(by rw [columns.starts.size_eq];omega)
  last : ∀g : Fin n,g.val+1=count→
    columns.ends.cells[g.val]'(by rw [columns.ends.size_eq];exact g.isLt)=n

end SSSP.Primitives
