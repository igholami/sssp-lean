import SSSP.Primitives.RetainedGroupKeyBoundaries

/-! The boundary scan's actual comparison results identify precisely the
changes in its two retained key columns. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

def retainedPairKey {capacity k l n : ℕ}
    (first : RetainedScalarArray capacity (Fin k) n)
    (second : RetainedScalarArray capacity (Fin l) n) (position : ℕ) :
    Option (Fin k)×Option (Fin l) :=
  (first.cells[position]?,second.cells[position]?)

theorem retainedPairKey_read {capacity k l n : ℕ} {live : List (ScalarSpan capacity)}
    (first : RetainedScalarArray capacity (Fin k) n) (fo : ScalarArrayOwnership live first)
    (second : RetainedScalarArray capacity (Fin l) n) (so : ScalarArrayOwnership live second)
    (i : Fin n) : retainedPairKey first second i.val=
      (some (readRetainedScalar first fo i).val,some (readRetainedScalar second so i).val) :=by
  simp only [retainedPairKey,Array.getElem?_eq_getElem (by rw [first.size_eq];exact i.isLt),
    Array.getElem?_eq_getElem (by rw [second.size_eq];exact i.isLt),readRetainedScalar_val]

def CompletedGroupKeyBoundaries {capacity n : ℕ} {live : List (ScalarSpan capacity)} {α : Type}
    (columns : GroupBoundaryColumns capacity n live) (count : ℕ) (key : ℕ→α) : Prop :=
  ∀position,0<position→position<n→
    (key (position-1)≠key position ↔∃i : Fin n,i.val<count ∧ columns.lo i=position)

theorem scanGroupBoundaries_key_boundaries {capacity k l : ℕ} (length : ℕ)
    {live : List (ScalarSpan capacity)}
    (first : RetainedScalarArray capacity (Fin k) length) (first_owned : ScalarArrayOwnership live first)
    (second : RetainedScalarArray capacity (Fin l) length) (second_owned : ScalarArrayOwnership live second)
    (cursor : ℕ) (group : Fin length) (hg : group.val<cursor)
    (previousFirst : Fin k) (previousSecond : Fin l)
    (columns : GroupBoundaryColumns capacity length live)
    (firstStarts : first.span.Disjoint columns.starts.span) (firstEnds : first.span.Disjoint columns.ends.span)
    (secondStarts : second.span.Disjoint columns.starts.span) (secondEnds : second.span.Disjoint columns.ends.span)
    (valid : OpenGroupPartition columns cursor group)
    (keys : GroupKeyBoundaries columns cursor group (retainedPairKey first second))
    (previous : retainedPairKey first second (cursor-1)=(some previousFirst,some previousSecond)) :
    CompletedGroupKeyBoundaries
      (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.columns
      (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
        columns firstStarts firstEnds secondStarts secondEnds).val.count.val
      (retainedPairKey first second) :=by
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
      have current : retainedPairKey first second cursor=(some cf.val,some cs.val) :=
        retainedPairKey_read first first_owned second second_owned index
      have flag : same=true ↔ retainedPairKey first second (cursor-1)=retainedPairKey first second cursor :=by
        rw [previous,current]
        simp only [same,Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq,Option.some.injEq,Fin.ext_iff]
        constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a.symm,b.symm⟩
      have nextKeys:=keys.update valid hc hg same flag
      have ht:=ih (length-(cursor+1)) (by omega) (cursor+1) updated.val.group updated.val.group_before cf.val cs.val
        updated.val.columns fs fe ss se (valid.update hc hg same) nextKeys (by simpa only [Nat.add_sub_cancel] using current) rfl
      rw [scanGroupBoundaries]
      simp only [Comp.emit_val,hc,decide_true,↓reduceDIte]
      exact ht
    · have full : cursor=length :=by have:=valid.cursor_le;omega
      subst cursor
      rw [scanGroupBoundaries]
      simp only [Comp.emit_val,Nat.lt_irrefl,decide_false,Bool.false_eq_true,↓reduceDIte]
      intro position positive before
      rw [keys position positive before]
      constructor
      · rintro ⟨i,used,entry⟩
        exact ⟨i,by change i.val<group.val+1;omega,entry⟩
      · rintro ⟨i,used,entry⟩
        exact ⟨i,by change i.val<group.val+1 at used;omega,entry⟩

end SSSP.Primitives
