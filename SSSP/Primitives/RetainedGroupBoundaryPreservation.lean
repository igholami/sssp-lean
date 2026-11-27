import SSSP.Primitives.RetainedGroupBoundarySteps

/-! Preservation facts for indexed equal-key scans. Boundary updates never
change a completed group's start or end, and every new start is an actual
in-range cursor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

theorem updateGroupBoundary_group_mono {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) (same : Bool) :
    group.val≤(updateGroupBoundary columns cursor hc group hg same).val.group.val :=by
  cases same <;> simp only [updateGroupBoundary_new_group,updateGroupBoundary_same_group] <;> omega

theorem updateGroupBoundary_start_before {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) (same : Bool) (i : Fin n) (hi : i.val≤group.val) :
    (updateGroupBoundary columns cursor hc group hg same).val.columns.starts.cells[i.val]'(by
      rw [(updateGroupBoundary columns cursor hc group hg same).val.columns.starts.size_eq];exact i.isLt)=
      columns.starts.cells[i.val]'(by rw [columns.starts.size_eq];exact i.isLt) :=by
  cases same
  · simp only [updateGroupBoundary_new_starts]
    simp only [Array.getElem_set,show group.val+1≠i.val by omega,↓reduceIte]
  · simp only [updateGroupBoundary_same_starts]

theorem updateGroupBoundary_starts_bounded {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) (same : Bool)
    (bounded : ∀i : Fin n,columns.starts.cells[i.val]'(by rw [columns.starts.size_eq];exact i.isLt)<n) :
    ∀i : Fin n,(updateGroupBoundary columns cursor hc group hg same).val.columns.starts.cells[i.val]'(by
      rw [(updateGroupBoundary columns cursor hc group hg same).val.columns.starts.size_eq];exact i.isLt)<n :=by
  intro i
  cases same
  · simp only [updateGroupBoundary_new_starts]
    simp only [Array.getElem_set]
    split
    · exact hc
    · exact bounded i
  · simp only [updateGroupBoundary_same_starts]
    exact bounded i


theorem scanGroupBoundaries_starts_bounded {capacity k l : ℕ} (length : ℕ) {live : List (ScalarSpan capacity)}
    (first : RetainedScalarArray capacity (Fin k) length) (first_owned : ScalarArrayOwnership live first)
    (second : RetainedScalarArray capacity (Fin l) length) (second_owned : ScalarArrayOwnership live second)
    (cursor : ℕ) (group : Fin length) (hg : group.val<cursor)
    (previousFirst : Fin k) (previousSecond : Fin l)
    (columns : GroupBoundaryColumns capacity length live)
    (firstStarts : first.span.Disjoint columns.starts.span) (firstEnds : first.span.Disjoint columns.ends.span)
    (secondStarts : second.span.Disjoint columns.starts.span) (secondEnds : second.span.Disjoint columns.ends.span)
    (bounded : ∀i : Fin length,columns.starts.cells[i.val]'(by rw [columns.starts.size_eq];exact i.isLt)<length) :
    let result:=(scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
      columns firstStarts firstEnds secondStarts secondEnds).val
    ∀i : Fin length,result.columns.starts.cells[i.val]'(by rw [result.columns.starts.size_eq];exact i.isLt)<length :=by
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
        have bnd:=updateGroupBoundary_starts_bounded columns cursor hc group hg same bounded
        have ht:=ih (length-(cursor+1)) (by omega) (cursor+1) updated.val.group updated.val.group_before cf.val cs.val
          updated.val.columns fs fe ss se bnd rfl
        rw [scanGroupBoundaries]
        simp only [Comp.emit_val,hc,decide_true,↓reduceDIte]
        exact ht
      · rw [scanGroupBoundaries]
        simp only [Comp.emit_val,hc,decide_false,Bool.false_eq_true,↓reduceDIte]
        exact bounded

end SSSP.Primitives
