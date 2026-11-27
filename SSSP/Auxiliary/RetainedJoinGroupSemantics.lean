import SSSP.Auxiliary.RetainedJoinGroupLoop
import SSSP.Auxiliary.RetainedJoinRangeCorrectness
import SSSP.Primitives.RetainedGroupBoundaryPartition

/-! Whole-loop soundness for the actual indexed join. Logical relations are
used only in these erased correctness proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary.StoredJoinRanges
open SSSP.Model SSSP.Primitives

theorem joinRetainedGroupRanges_valid {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (groupCount : ℕ) (hc : groupCount≤n) (columns : GroupBoundaryColumns capacity n live)
    (valid : ∀g : Fin n,g.val<groupCount→columns.lo g≤columns.hi g ∧columns.hi g≤n)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n) (orderPermission : ScalarArrayOwnership live order)
    (compatiblePair : Fin requests→Fin rows→Prop)
    (compatible : ∀g : Fin n,g.val<groupCount→RangeCompatible compatiblePair order (columns.lo g) (columns.hi g))
    (cursor : ℕ) (pointers : RetainedScalarArray capacity ℕ requests) (permission : ScalarArrayOwnership live pointers)
    (orderSeparate : order.span.Disjoint pointers.span) (startsSeparate : columns.starts.span.Disjoint pointers.span)
    (endsSeparate : columns.ends.span.Disjoint pointers.span) (request : Fin requests)
    (prior : PointerValid compatiblePair pointers request) :
    PointerValid compatiblePair
      (joinRetainedGroupRanges groupCount hc columns valid order orderPermission cursor pointers permission
        orderSeparate startsSeparate endsSeparate).val.pointers request :=by
  induction hb : groupCount-cursor using Nat.strong_induction_on generalizing cursor pointers with
  | h budget ih=>
      by_cases hh : cursor<groupCount
      · let index : Fin n:=⟨cursor,by omega⟩
        let lo:=readRetainedScalar columns.starts columns.starts_owned index
        let hi:=readRetainedScalar columns.ends columns.ends_owned index
        have hhi : hi.val≤n :=by rw [readRetainedScalar_val];exact (valid index hh).2
        let found:=Comp.invoke fun _=>scanJoinRows order orderPermission hi.val hhi lo.val (⟨0+0,by omega⟩ : Fin (rows+1))
        let written:=Comp.invoke fun _=>scatterJoinRequests order orderPermission hi.val hhi lo.val found.val pointers permission orderSeparate
        have hspan : written.val.span=pointers.span :=scatterJoinRequests_span _ _ _ _ _ _ _ _ _
        have hw : ScalarArrayOwnership live written.val :=scatterJoinRequests_owned _ _ _ _ _ _ _ _ _
        have os : order.span.Disjoint written.val.span :=by rw [hspan];exact orderSeparate
        have ss : columns.starts.span.Disjoint written.val.span :=by rw [hspan];exact startsSeparate
        have es : columns.ends.span.Disjoint written.val.span :=by rw [hspan];exact endsSeparate
        have current : RangeCompatible compatiblePair order lo.val hi.val :=by
          simpa only [lo,hi,readRetainedScalar_val,GroupBoundaryColumns.lo,GroupBoundaryColumns.hi] using compatible index hh
        have hp : PointerValid compatiblePair written.val request :=by
          simpa only [written,found,Comp.invoke_val] using
            scatterSelectedRange_valid compatiblePair order orderPermission lo.val hi.val hhi current pointers permission orderSeparate request prior
        have ht:=ih (groupCount-(cursor+1)) (by omega) (cursor+1) written.val hw os ss es hp rfl
        rw [joinRetainedGroupRanges]
        simp only [Comp.emit_val,hh,decide_true,↓reduceDIte,Comp.invoke_val]
        exact ht
      · rw [joinRetainedGroupRanges]
        simpa only [Comp.emit_val,hh,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val] using prior

/-- A request occurs in one of the not-yet-processed retained ranges. -/
def remainingGroupRequest {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (cursor count : ℕ) (request : Fin requests) : Prop :=
  ∃g : Fin n,cursor≤g.val ∧g.val<count ∧rangeContainsRequest order (columns.lo g) (columns.hi g) request

theorem joinRetainedGroupRanges_present {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (groupCount : ℕ) (hc : groupCount≤n) (columns : GroupBoundaryColumns capacity n live)
    (valid : ∀g : Fin n,g.val<groupCount→columns.lo g≤columns.hi g ∧columns.hi g≤n)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n) (orderPermission : ScalarArrayOwnership live order)
    (coverage : ∀g : Fin n,g.val<groupCount→RangeRowCoverage order (columns.lo g) (columns.hi g))
    (cursor : ℕ) (pointers : RetainedScalarArray capacity ℕ requests) (permission : ScalarArrayOwnership live pointers)
    (orderSeparate : order.span.Disjoint pointers.span) (startsSeparate : columns.starts.span.Disjoint pointers.span)
    (endsSeparate : columns.ends.span.Disjoint pointers.span) (request : Fin requests)
    (prior : 0<pointerView pointers request ∨remainingGroupRequest columns order cursor groupCount request) :
    0<pointerView (joinRetainedGroupRanges groupCount hc columns valid order orderPermission cursor pointers permission
      orderSeparate startsSeparate endsSeparate).val.pointers request :=by
  induction hb : groupCount-cursor using Nat.strong_induction_on generalizing cursor pointers with
  | h budget ih=>
      by_cases hh : cursor<groupCount
      · let index : Fin n:=⟨cursor,by omega⟩
        let lo:=readRetainedScalar columns.starts columns.starts_owned index
        let hi:=readRetainedScalar columns.ends columns.ends_owned index
        have hhi : hi.val≤n :=by rw [readRetainedScalar_val];exact (valid index hh).2
        let found:=Comp.invoke fun _=>scanJoinRows order orderPermission hi.val hhi lo.val (⟨0+0,by omega⟩ : Fin (rows+1))
        let written:=Comp.invoke fun _=>scatterJoinRequests order orderPermission hi.val hhi lo.val found.val pointers permission orderSeparate
        have hspan : written.val.span=pointers.span :=scatterJoinRequests_span _ _ _ _ _ _ _ _ _
        have hw : ScalarArrayOwnership live written.val :=scatterJoinRequests_owned _ _ _ _ _ _ _ _ _
        have os : order.span.Disjoint written.val.span :=by rw [hspan];exact orderSeparate
        have ss : columns.starts.span.Disjoint written.val.span :=by rw [hspan];exact startsSeparate
        have es : columns.ends.span.Disjoint written.val.span :=by rw [hspan];exact endsSeparate
        have current : RangeRowCoverage order lo.val hi.val :=by
          simpa only [lo,hi,readRetainedScalar_val,GroupBoundaryColumns.lo,GroupBoundaryColumns.hi] using coverage index hh
        have nextPrior : 0<pointerView written.val request ∨remainingGroupRequest columns order (cursor+1) groupCount request :=by
          rcases prior with positive|⟨g,hg,hgc,contains⟩
          · left
            simpa only [written,found,Comp.invoke_val] using
              scatterSelectedRange_present order orderPermission lo.val hi.val hhi current pointers permission orderSeparate request (Or.inl positive)
          · by_cases same : g=index
            · subst g
              left
              have contains' : rangeContainsRequest order lo.val hi.val request :=by
                simpa only [lo,hi,readRetainedScalar_val,GroupBoundaryColumns.lo,GroupBoundaryColumns.hi] using contains
              simpa only [written,found,Comp.invoke_val] using
                scatterSelectedRange_present order orderPermission lo.val hi.val hhi current pointers permission orderSeparate request (Or.inr contains')
            · right
              exact ⟨g,by have hne:=Fin.val_ne_of_ne same;dsimp only [index] at hne;omega,hgc,contains⟩
        have ht:=ih (groupCount-(cursor+1)) (by omega) (cursor+1) written.val hw os ss es nextPrior rfl
        rw [joinRetainedGroupRanges]
        simp only [Comp.emit_val,hh,decide_true,↓reduceDIte,Comp.invoke_val]
        exact ht
      · have positive : 0<pointerView pointers request :=by
          rcases prior with positive|⟨g,hg,hgc,_⟩
          · exact positive
          · omega
        rw [joinRetainedGroupRanges]
        simpa only [Comp.emit_val,hh,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val] using positive

end SSSP.Auxiliary.StoredJoinRanges
