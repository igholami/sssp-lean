import SSSP.Auxiliary.StoredJoinRanges
import SSSP.Primitives.RetainedGroupBoundaryScan

/-! Join an indexed range table in the same live arena. Every source range is
read from scalar columns. Row selection and request scatter execute their
actual range loops. No List-of-groups value is built or traversed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary.StoredJoinRanges
open SSSP.Model SSSP.Primitives

structure GroupJoinResult {capacity requests : ℕ} {live : List (ScalarSpan capacity)}
    (before : RetainedScalarArray capacity ℕ requests) where
  pointers : RetainedScalarArray capacity ℕ requests
  permission : ScalarArrayOwnership live pointers
  span_eq : pointers.span=before.span

noncomputable def joinRetainedGroupRanges {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (groupCount : ℕ) (hc : groupCount≤n)
    (columns : GroupBoundaryColumns capacity n live)
    (valid : ∀g : Fin n,g.val<groupCount→
      columns.starts.cells[g.val]'(by rw [columns.starts.size_eq];exact g.isLt)≤
      columns.ends.cells[g.val]'(by rw [columns.ends.size_eq];exact g.isLt) ∧
      columns.ends.cells[g.val]'(by rw [columns.ends.size_eq];exact g.isLt)≤n)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order)
    (cursor : ℕ) (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers)
    (orderSeparate : order.span.Disjoint pointers.span)
    (startsSeparate : columns.starts.span.Disjoint pointers.span)
    (endsSeparate : columns.ends.span.Disjoint pointers.span) : Comp (GroupJoinResult (live:=live) pointers) :=by
  let tested:=Comp.emit .wordCmp (decide (cursor<groupCount))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (GroupJoinResult (live:=live) pointers) :=if h : branch.val=true then by
      have hh : cursor<groupCount :=of_decide_eq_true h
      let index : Fin n:=⟨cursor,by omega⟩
      let lo:=readRetainedScalar columns.starts columns.starts_owned index
      let hi:=readRetainedScalar columns.ends columns.ends_owned index
      have hhi : hi.val≤n :=by rw [readRetainedScalar_val];exact (valid index hh).2
      let zero:=Comp.emit .wordAdd (0+0)
      let found:=Comp.invoke fun _=>scanJoinRows order orderPermission hi.val hhi lo.val
        ⟨zero.val,by change 0<rows+1;omega⟩
      let written:=Comp.invoke fun _=>scatterJoinRequests order orderPermission hi.val hhi lo.val found.val pointers permission orderSeparate
      have hspan : written.val.span=pointers.span :=scatterJoinRequests_span _ _ _ _ _ _ _ _ _
      have hw : ScalarArrayOwnership live written.val :=scatterJoinRequests_owned _ _ _ _ _ _ _ _ _
      let next:=Comp.emit .wordAdd (cursor+1)
      let tail:=joinRetainedGroupRanges groupCount hc columns valid order orderPermission next.val written.val hw
        (by rw [hspan];exact orderSeparate) (by rw [hspan];exact startsSeparate) (by rw [hspan];exact endsSeparate)
      exact {
        val:={pointers:=tail.val.pointers,permission:=tail.val.permission,span_eq:=tail.val.span_eq.trans hspan}
        trace:=lo.trace++hi.trace++zero.trace++found.trace++written.trace++next.trace++[.call]++tail.trace }
    else Comp.pure {pointers:=pointers,permission:=permission,span_eq:=rfl}
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}
termination_by groupCount-cursor
decreasing_by
  simp_all only [Comp.emit_val]
  omega


/-- A specification-only sum of the widths of the remaining retained ranges. -/
def remainingRangeWidth (width : ℕ→ℕ) (cursor : ℕ) : ℕ→ℕ
  | 0=>0
  | remaining+1=>width cursor+remainingRangeWidth width (cursor+1) remaining

def storedRangeWidth {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (group : ℕ) : ℕ :=
  if h : group<n then
    columns.ends.cells[group]'(by rw [columns.ends.size_eq];exact h)-
      columns.starts.cells[group]'(by rw [columns.starts.size_eq];exact h)
  else 0

theorem joinRetainedGroupRanges_cost {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (groupCount : ℕ) (hc : groupCount≤n)
    (columns : GroupBoundaryColumns capacity n live)
    (valid : ∀g : Fin n,g.val<groupCount→
      columns.starts.cells[g.val]'(by rw [columns.starts.size_eq];exact g.isLt)≤
      columns.ends.cells[g.val]'(by rw [columns.ends.size_eq];exact g.isLt) ∧
      columns.ends.cells[g.val]'(by rw [columns.ends.size_eq];exact g.isLt)≤n)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order)
    (cursor : ℕ) (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers)
    (orderSeparate : order.span.Disjoint pointers.span)
    (startsSeparate : columns.starts.span.Disjoint pointers.span)
    (endsSeparate : columns.ends.span.Disjoint pointers.span) :
    (joinRetainedGroupRanges groupCount hc columns valid order orderPermission cursor pointers permission
      orderSeparate startsSeparate endsSeparate).cost≤20*(groupCount-cursor)+
        26*remainingRangeWidth (storedRangeWidth columns) cursor (groupCount-cursor)+2 :=by
  induction hb : groupCount-cursor using Nat.strong_induction_on generalizing cursor pointers with
  | h budget ih=>
      subst budget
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
        have ht:=ih (groupCount-(cursor+1)) (by omega) (cursor+1) written.val hw os ss es rfl
        have hlo:=readRetainedScalar_cost columns.starts columns.starts_owned index
        have hup:=readRetainedScalar_cost columns.ends columns.ends_owned index
        have hscan:=scanJoinRows_cost order orderPermission hi.val hhi lo.val (⟨0+0,by omega⟩ : Fin (rows+1))
        have hscatter:=scatterJoinRequests_cost order orderPermission hi.val hhi lo.val found.val pointers permission orderSeparate
        have width : storedRangeWidth columns cursor=hi.val-lo.val :=by
          simp only [storedRangeWidth,show cursor<n by omega,↓reduceDIte,lo,hi,readRetainedScalar_val,index]
        have sum : remainingRangeWidth (storedRangeWidth columns) cursor (groupCount-cursor)=
            storedRangeWidth columns cursor+
              remainingRangeWidth (storedRangeWidth columns) (cursor+1) (groupCount-(cursor+1)) :=by
          rw [show groupCount-cursor=(groupCount-(cursor+1))+1 by omega]
          rfl
        rw [joinRetainedGroupRanges]
        simp only [Comp.emit_val,hh,decide_true,↓reduceDIte,Comp.cost,List.length_append,
          Comp.emit,List.length_cons,List.length_nil,Comp.invoke_trace]
        simp only [Comp.cost] at ht hlo hup hscan hscatter
        dsimp only [index,lo,hi,found,written] at ht hlo hup hscan hscatter width
        simp only [Comp.invoke_val] at ht hscan hscatter ⊢
        omega
      · rw [joinRetainedGroupRanges]
        simp only [Comp.emit_val,hh,decide_false,Bool.false_eq_true,↓reduceDIte,
          Comp.cost,Comp.emit,Comp.pure,List.length_append,List.length_cons,List.length_nil]
        omega

end SSSP.Auxiliary.StoredJoinRanges
