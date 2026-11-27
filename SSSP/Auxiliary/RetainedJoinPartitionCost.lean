import SSSP.Auxiliary.RetainedJoinGroupLoop
import SSSP.Primitives.RetainedGroupRangeSpec

/-! Contiguous retained range cells telescope to the actual input length.
The linear join bound follows from this structural output certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary.StoredJoinRanges
open SSSP.Model SSSP.Primitives

private def partitionPosition {capacity n count : ℕ} {live : List (ScalarSpan capacity)}
    {columns : GroupBoundaryColumns capacity n live} (partition : GroupRangePartition columns count) (cursor : ℕ) : ℕ :=
  if h : cursor<count then columns.starts.cells[cursor]'(by rw [columns.starts.size_eq];have:=partition.count_le;omega) else n

private theorem remainingRangeWidth_partition {capacity n count : ℕ} {live : List (ScalarSpan capacity)}
    {columns : GroupBoundaryColumns capacity n live} (partition : GroupRangePartition columns count)
    (cursor : ℕ) (hc : cursor≤count) :
    remainingRangeWidth (storedRangeWidth columns) cursor (count-cursor)=n-partitionPosition partition cursor :=by
  induction hb : count-cursor using Nat.strong_induction_on generalizing cursor with
  | h budget ih=>
      subst budget
      by_cases hh : cursor<count
      · have hn : cursor<n :=hh.trans_le partition.count_le
        let g : Fin n:=⟨cursor,hn⟩
        have hv:=partition.valid g hh
        have ht:=ih (count-(cursor+1)) (by omega) (cursor+1) (by omega) rfl
        have link : partitionPosition partition (cursor+1)=
            columns.ends.cells[cursor]'(by rw [columns.ends.size_eq];exact hn) :=by
          by_cases next : cursor+1<count
          · simp only [partitionPosition,next,↓reduceDIte]
            exact (partition.adjacent g next).symm
          · have last : cursor+1=count :=by omega
            simp only [partitionPosition,next,↓reduceDIte]
            exact (partition.last g last).symm
        have recur : remainingRangeWidth (storedRangeWidth columns) cursor (count-cursor)=
            storedRangeWidth columns cursor+remainingRangeWidth (storedRangeWidth columns) (cursor+1) (count-(cursor+1)) :=by
          rw [show count-cursor=(count-(cursor+1))+1 by omega]
          rfl
        rw [recur,ht,link]
        simp only [storedRangeWidth,hn,↓reduceDIte,partitionPosition,hh]
        dsimp only [g] at hv
        omega
      · have same : cursor=count :=by omega
        subst cursor
        simp only [Nat.sub_self,remainingRangeWidth,partitionPosition,lt_self_iff_false,↓reduceDIte]

theorem remainingRangeWidth_total {capacity n count : ℕ} {live : List (ScalarSpan capacity)}
    {columns : GroupBoundaryColumns capacity n live} (partition : GroupRangePartition columns count) :
    remainingRangeWidth (storedRangeWidth columns) 0 count=n :=by
  have h:=remainingRangeWidth_partition partition 0 (Nat.zero_le count)
  by_cases hc : 0<count
  · simpa only [Nat.sub_zero,partitionPosition,hc,↓reduceDIte,partition.first hc] using h
  · have hz : count=0 :=by omega
    have hn:=partition.empty hz
    subst count
    simpa only [remainingRangeWidth] using hn.symm

theorem joinRetainedGroupRanges_cost_partition {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (groupCount : ℕ) (columns : GroupBoundaryColumns capacity n live)
    (partition : GroupRangePartition columns groupCount)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order)
    (pointers : RetainedScalarArray capacity ℕ requests) (permission : ScalarArrayOwnership live pointers)
    (orderSeparate : order.span.Disjoint pointers.span)
    (startsSeparate : columns.starts.span.Disjoint pointers.span)
    (endsSeparate : columns.ends.span.Disjoint pointers.span) :
    (joinRetainedGroupRanges groupCount partition.count_le columns partition.valid order orderPermission 0 pointers permission
      orderSeparate startsSeparate endsSeparate).cost≤46*n+2 :=by
  have h:=joinRetainedGroupRanges_cost groupCount partition.count_le columns partition.valid order orderPermission 0
    pointers permission orderSeparate startsSeparate endsSeparate
  rw [Nat.sub_zero,remainingRangeWidth_total partition] at h
  have hn:=partition.count_le
  omega

end SSSP.Auxiliary.StoredJoinRanges
