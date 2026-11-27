import SSSP.Primitives.RetainedGroupBoundarySteps
import SSSP.Primitives.RetainedGroupRangeSpec

/-! Contiguous range semantics of the actual scalar boundary scan. All array
inspection in these definitions is an erased specification of retained cells. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace GroupBoundaryColumns
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

def lo (columns : GroupBoundaryColumns capacity n live) (i : Fin n) : ℕ :=
  columns.starts.cells[i.val]'(by rw [columns.starts.size_eq];exact i.isLt)
def hi (columns : GroupBoundaryColumns capacity n live) (i : Fin n) : ℕ :=
  columns.ends.cells[i.val]'(by rw [columns.ends.size_eq];exact i.isLt)

theorem update_lo (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) (same : Bool) (i : Fin n) :
    (updateGroupBoundary columns cursor hc group hg same).val.columns.lo i=
      if same=true then columns.lo i else if i.val=group.val+1 then cursor else columns.lo i :=by
  cases same
  · simp only [lo,updateGroupBoundary_new_starts,Array.getElem_set,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> simp_all
  · simp only [lo,updateGroupBoundary_same_starts,↓reduceIte]

theorem update_hi (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) (same : Bool) (i : Fin n) :
    (updateGroupBoundary columns cursor hc group hg same).val.columns.hi i=
      if same=true then columns.hi i else if i=group then cursor else columns.hi i :=by
  cases same
  · simp only [hi,updateGroupBoundary_new_ends,Array.getElem_set,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> simp_all [Fin.ext_iff]
  · simp only [hi,updateGroupBoundary_same_ends,↓reduceIte]
end GroupBoundaryColumns

structure OpenGroupPartition {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (group : Fin n) : Prop where
  cursor_le : cursor≤n
  first : columns.lo ⟨0,by have:=group.isLt;omega⟩=0
  starts : ∀i : Fin n,i.val≤group.val→columns.lo i<cursor
  closed : ∀i : Fin n,∀earlier : i.val<group.val,
    columns.lo i<columns.hi i ∧
    columns.hi i=columns.lo ⟨i.val+1,by have:=group.isLt;omega⟩

theorem OpenGroupPartition.update {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    {columns : GroupBoundaryColumns capacity n live} {cursor : ℕ} {group : Fin n}
    (valid : OpenGroupPartition columns cursor group) (hc : cursor<n) (hg : group.val<cursor)
    (same : Bool) :
    OpenGroupPartition (updateGroupBoundary columns cursor hc group hg same).val.columns
      (cursor+1) (updateGroupBoundary columns cursor hc group hg same).val.group :=by
  cases same
  · refine ⟨by omega,?_,?_,?_⟩
    · rw [GroupBoundaryColumns.update_lo]
      simp only [Bool.false_eq_true,↓reduceIte]
      have different : (0 : ℕ)≠group.val+1 :=by omega
      simp only [different,↓reduceIte]
      exact valid.first
    · intro i used
      rw [GroupBoundaryColumns.update_lo]
      simp only [Bool.false_eq_true,↓reduceIte]
      simp only [updateGroupBoundary_new_group] at used
      split_ifs with boundary
      · omega
      · have old:=valid.starts i (by omega)
        omega
    · intro i earlier
      simp only [updateGroupBoundary_new_group] at earlier
      rw [GroupBoundaryColumns.update_lo,GroupBoundaryColumns.update_hi,GroupBoundaryColumns.update_lo]
      simp only [Bool.false_eq_true,↓reduceIte]
      have notNew : i.val≠group.val+1 :=by omega
      simp only [notNew,↓reduceIte]
      by_cases last : i=group
      · subst i
        simp only [ite_true]
        exact ⟨valid.starts group le_rfl,by simp⟩
      · have old : i.val<group.val :=by have different:=Fin.val_ne_of_ne last;omega
        have previous:=valid.closed i old
        have nextOld : i.val+1≠group.val+1 :=by omega
        simpa only [last,nextOld,↓reduceIte] using previous
  · refine ⟨by omega,?_,?_,?_⟩
    · simpa only [GroupBoundaryColumns.update_lo,↓reduceIte] using valid.first
    · intro i used
      simp only [updateGroupBoundary_same_group] at used
      simp only [GroupBoundaryColumns.update_lo,↓reduceIte]
      have old:=valid.starts i used
      omega
    · intro i earlier
      simp only [updateGroupBoundary_same_group] at earlier
      simpa only [GroupBoundaryColumns.update_lo,GroupBoundaryColumns.update_hi,↓reduceIte]
        using valid.closed i earlier

theorem OpenGroupPartition.close {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    {columns : GroupBoundaryColumns capacity n live} {group : Fin n}
    (valid : OpenGroupPartition columns n group)
    (after : GroupBoundaryColumns capacity n live)
    (sameStarts : after.starts.cells=columns.starts.cells)
    (closedEnd : after.ends.cells=columns.ends.cells.set group.val n
      (by rw [columns.ends.size_eq];exact group.isLt)) :
    GroupRangePartition after (group.val+1) :=by
  have los : ∀i,after.lo i=columns.lo i :=by
    intro i
    simp only [GroupBoundaryColumns.lo,sameStarts]
  have his : ∀i,after.hi i=if i=group then n else columns.hi i :=by
    intro i
    simp only [GroupBoundaryColumns.hi,closedEnd,Array.getElem_set]
    split_ifs <;> simp_all [Fin.ext_iff]
  refine ⟨by have:=group.isLt;omega,by omega,?_,?_,?_,?_⟩
  · intro i used
    change after.lo i≤after.hi i ∧ after.hi i≤n
    rw [los,his]
    by_cases last : i=group
    · subst i
      simp only [ite_true,le_refl,and_true]
      exact (valid.starts group le_rfl).le
    · simp only [last,↓reduceIte]
      have earlier : i.val<group.val :=by have different:=Fin.val_ne_of_ne last;omega
      have previous:=valid.closed i earlier
      have next:=valid.starts ⟨i.val+1,by have:=group.isLt;omega⟩ (by change i.val+1≤group.val;omega)
      exact ⟨previous.1.le,by rw [previous.2];exact next.le⟩
  · intro positive
    change after.lo ⟨0,by have:=group.isLt;omega⟩=0
    rw [los]
    exact valid.first
  · intro i next
    change after.hi i=after.lo ⟨i.val+1,by have:=group.isLt;omega⟩
    rw [his,los]
    have earlier : i.val<group.val :=by omega
    have different : i≠group :=by intro same;subst i;omega
    simp only [different,↓reduceIte]
    exact (valid.closed i earlier).2
  · intro i last
    change after.hi i=n
    rw [his]
    have same : i=group :=Fin.ext (by omega)
    simp only [same,ite_true]

theorem OpenGroupPartition.close_strict {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    {columns : GroupBoundaryColumns capacity n live} {group : Fin n}
    (valid : OpenGroupPartition columns n group)
    (after : GroupBoundaryColumns capacity n live)
    (sameStarts : after.starts.cells=columns.starts.cells)
    (closedEnd : after.ends.cells=columns.ends.cells.set group.val n
      (by rw [columns.ends.size_eq];exact group.isLt)) :
    ∀i : Fin n,i.val<group.val+1→after.lo i<after.hi i :=by
  intro i used
  have los : after.lo i=columns.lo i :=by
    simp only [GroupBoundaryColumns.lo,sameStarts]
  have his : after.hi i=if i=group then n else columns.hi i :=by
    simp only [GroupBoundaryColumns.hi,closedEnd,Array.getElem_set]
    split_ifs <;> simp_all [Fin.ext_iff]
  rw [los,his]
  by_cases same : i=group
  · subst i
    simp only [ite_true]
    exact valid.starts group le_rfl
  · simp only [same,↓reduceIte]
    exact (valid.closed i (by have different:=Fin.val_ne_of_ne same;omega)).1

theorem scanGroupBoundaries_partition_strict {capacity k l : ℕ} (length : ℕ)
    {live : List (ScalarSpan capacity)}
    (first : RetainedScalarArray capacity (Fin k) length) (first_owned : ScalarArrayOwnership live first)
    (second : RetainedScalarArray capacity (Fin l) length) (second_owned : ScalarArrayOwnership live second)
    (cursor : ℕ) (group : Fin length) (hg : group.val<cursor)
    (previousFirst : Fin k) (previousSecond : Fin l)
    (columns : GroupBoundaryColumns capacity length live)
    (firstStarts : first.span.Disjoint columns.starts.span) (firstEnds : first.span.Disjoint columns.ends.span)
    (secondStarts : second.span.Disjoint columns.starts.span) (secondEnds : second.span.Disjoint columns.ends.span)
    (valid : OpenGroupPartition columns cursor group) :
    GroupRangePartition
      (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.columns
      (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.count.val ∧
    ∀i : Fin length,
      i.val<(scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.count.val→
      (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.columns.lo i<
      (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.columns.hi i :=by
  induction hb : length-cursor using Nat.strong_induction_on generalizing cursor group columns previousFirst previousSecond with
  | h budget ih=>
    by_cases hc : cursor<length
    · let index : Fin length:=⟨cursor,hc⟩
      let cf:=readRetainedScalar first first_owned index
      let cs:=readRetainedScalar second second_owned index
      let same:=decide (cf.val.val=previousFirst.val)&&decide (cs.val.val=previousSecond.val)
      let updated:=updateGroupBoundary columns cursor hc group hg same
      have fs : first.span.Disjoint updated.val.columns.starts.span :=by rw [updated.val.starts_span];exact firstStarts
      have fe : first.span.Disjoint updated.val.columns.ends.span :=by rw [updated.val.ends_span];exact firstEnds
      have ss : second.span.Disjoint updated.val.columns.starts.span :=by rw [updated.val.starts_span];exact secondStarts
      have se : second.span.Disjoint updated.val.columns.ends.span :=by rw [updated.val.ends_span];exact secondEnds
      have ht:=ih (length-(cursor+1)) (by omega) (cursor+1) updated.val.group updated.val.group_before cf.val cs.val
        updated.val.columns fs fe ss se (valid.update hc hg same) rfl
      rw [scanGroupBoundaries]
      simp only [Comp.emit_val,hc,decide_true,↓reduceDIte]
      exact ht
    · have full : cursor=length :=by have:=valid.cursor_le;omega
      subst cursor
      rw [scanGroupBoundaries]
      simp only [Comp.emit_val,Nat.lt_irrefl,decide_false,Bool.false_eq_true,↓reduceDIte]
      constructor
      · apply valid.close
        · rfl
        · exact writeRetainedScalar_cells columns.ends columns.ends_owned group length
      · apply valid.close_strict
        · rfl
        · exact writeRetainedScalar_cells columns.ends columns.ends_owned group length

theorem scanGroupBoundaries_partition {capacity k l : ℕ} (length : ℕ)
    {live : List (ScalarSpan capacity)}
    (first : RetainedScalarArray capacity (Fin k) length) (first_owned : ScalarArrayOwnership live first)
    (second : RetainedScalarArray capacity (Fin l) length) (second_owned : ScalarArrayOwnership live second)
    (cursor : ℕ) (group : Fin length) (hg : group.val<cursor)
    (previousFirst : Fin k) (previousSecond : Fin l)
    (columns : GroupBoundaryColumns capacity length live)
    (firstStarts : first.span.Disjoint columns.starts.span) (firstEnds : first.span.Disjoint columns.ends.span)
    (secondStarts : second.span.Disjoint columns.starts.span) (secondEnds : second.span.Disjoint columns.ends.span)
    (valid : OpenGroupPartition columns cursor group) :
    GroupRangePartition
      (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.columns
      (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.count.val :=by
  exact (scanGroupBoundaries_partition_strict length first first_owned second second_owned cursor group hg
    previousFirst previousSecond columns firstStarts firstEnds secondStarts secondEnds valid).1

end SSSP.Primitives
