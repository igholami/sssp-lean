import SSSP.Primitives.RetainedGroupBoundaryPartition

/-! Exact key-change positions are the starts written by the boundary scan.
This is an erased semantic invariant over the actual scalar start column. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

def GroupKeyBoundaries {capacity n : ℕ} {live : List (ScalarSpan capacity)} {α : Type}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (group : Fin n)
    (key : ℕ→α) : Prop :=
  ∀position,0<position→position<cursor→
    (key (position-1)≠key position ↔
      ∃i : Fin n,i.val≤group.val ∧ columns.lo i=position)

theorem GroupKeyBoundaries.update {capacity n : ℕ} {live : List (ScalarSpan capacity)} {α : Type}
    {columns : GroupBoundaryColumns capacity n live} {cursor : ℕ} {group : Fin n} {key : ℕ→α}
    (partition : OpenGroupPartition columns cursor group)
    (keys : GroupKeyBoundaries columns cursor group key)
    (hc : cursor<n) (hg : group.val<cursor) (same : Bool)
    (flag : same=true ↔ key (cursor-1)=key cursor) :
    GroupKeyBoundaries (updateGroupBoundary columns cursor hc group hg same).val.columns
      (cursor+1) (updateGroupBoundary columns cursor hc group hg same).val.group key :=by
  intro position positive before
  cases same
  · have different : key (cursor-1)≠key cursor :=by
      intro eq
      have impossible:=flag.mpr eq
      cases impossible
    simp only [updateGroupBoundary_new_group]
    by_cases old : position<cursor
    · rw [keys position positive old]
      constructor
      · rintro ⟨i,used,entry⟩
        refine ⟨i,by omega,?_⟩
        rw [GroupBoundaryColumns.update_lo]
        simp only [Bool.false_eq_true,↓reduceIte]
        have notNew : i.val≠group.val+1 :=by omega
        simpa only [notNew,↓reduceIte] using entry
      · rintro ⟨i,used,entry⟩
        rw [GroupBoundaryColumns.update_lo] at entry
        simp only [Bool.false_eq_true,↓reduceIte] at entry
        by_cases boundary : i.val=group.val+1
        · simp only [boundary,ite_true] at entry
          omega
        · simp only [boundary,↓reduceIte] at entry
          exact ⟨i,by omega,entry⟩
    · have atEnd : position=cursor :=by omega
      subst position
      constructor
      · intro _
        refine ⟨⟨group.val+1,by have:=group.isLt;omega⟩,le_rfl,?_⟩
        rw [GroupBoundaryColumns.update_lo]
        simp only [Bool.false_eq_true,↓reduceIte]
      · intro _
        exact different
  · have equal : key (cursor-1)=key cursor :=flag.mp rfl
    simp only [updateGroupBoundary_same_group]
    by_cases old : position<cursor
    · rw [keys position positive old]
      simp only [GroupBoundaryColumns.update_lo,↓reduceIte]
    · have atEnd : position=cursor :=by omega
      subst position
      constructor
      · intro different
        exact False.elim (different equal)
      · rintro ⟨i,used,entry⟩
        simp only [GroupBoundaryColumns.update_lo,↓reduceIte] at entry
        have earlier:=partition.starts i used
        omega

end SSSP.Primitives
