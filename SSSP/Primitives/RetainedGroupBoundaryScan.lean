import SSSP.Primitives.RetainedScalarArray
import SSSP.Model.ControlPrimitives

/-! Maximal equal-pair runs in retained scalar key columns. The actual loop
compares both returned key words, combines the flags, and branches on that
returned flag. Start/end cells are updated by addressed scalar stores. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure GroupBoundaryColumns (capacity n : ℕ) (live : List (ScalarSpan capacity)) where
  starts : RetainedScalarArray capacity ℕ n
  ends : RetainedScalarArray capacity ℕ n
  starts_owned : ScalarArrayOwnership live starts
  ends_owned : ScalarArrayOwnership live ends
  separate : starts.span.Disjoint ends.span

structure GroupBoundaryUpdate {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (before : GroupBoundaryColumns capacity n live) (cursor : ℕ) where
  columns : GroupBoundaryColumns capacity n live
  group : Fin n
  group_before : group.val<cursor+1
  starts_span : columns.starts.span=before.starts.span
  ends_span : columns.ends.span=before.ends.span

@[inline] def updateGroupBoundary {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) (same : Bool) :
    Comp (GroupBoundaryUpdate columns cursor) :=by
  let branch:=Comp.emit .branch same
  let run : Comp (GroupBoundaryUpdate columns cursor) :=if h : branch.val=true then
      Comp.pure {
        columns:=columns
        group:=group
        group_before:=by omega
        starts_span:=rfl
        ends_span:=rfl }
    else by
      let ended:=writeRetainedScalar columns.ends columns.ends_owned group cursor
      let next:=Comp.emit .wordAdd (group.val+1)
      have hn : next.val<n :=by change group.val+1<n;omega
      let started:=writeRetainedScalar columns.starts columns.starts_owned ⟨next.val,hn⟩ cursor
      let result : GroupBoundaryColumns capacity n live := {
        starts:=started.val
        ends:=ended.val
        starts_owned:=writeRetainedScalar_owned _ _ _ _
        ends_owned:=writeRetainedScalar_owned _ _ _ _
        separate:=by rw [writeRetainedScalar_span,writeRetainedScalar_span];exact columns.separate }
      exact {
        val := {
          columns:=result
          group:=⟨next.val,hn⟩
          group_before:=by change group.val+1<cursor+1;omega
          starts_span:=writeRetainedScalar_span columns.starts columns.starts_owned ⟨next.val,hn⟩ cursor
          ends_span:=writeRetainedScalar_span columns.ends columns.ends_owned group cursor }
        trace:=ended.trace++next.trace++started.trace }
  exact {val:=run.val,trace:=branch.trace++run.trace}

theorem updateGroupBoundary_cost {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (columns : GroupBoundaryColumns capacity n live) (cursor : ℕ) (hc : cursor<n)
    (group : Fin n) (hg : group.val<cursor) (same : Bool) :
    (updateGroupBoundary columns cursor hc group hg same).cost≤10 :=by
  cases same
  · unfold updateGroupBoundary
    simp only [Comp.emit_val,Bool.false_eq_true,↓reduceDIte,Comp.cost,List.length_append]
    have he:=writeRetainedScalar_cost columns.ends columns.ends_owned group cursor
    have hs:=writeRetainedScalar_cost columns.starts columns.starts_owned
      (⟨group.val+1,by omega⟩ : Fin n) cursor
    simp only [Comp.cost] at he hs
    simp only [Comp.emit,List.length_cons,List.length_nil]
    omega
  · simp [updateGroupBoundary,Comp.emit,Comp.pure,Comp.cost]

structure GroupBoundaryRun {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (before : GroupBoundaryColumns capacity n live) where
  columns : GroupBoundaryColumns capacity n live
  count : Fin (n+1)
  starts_span : columns.starts.span=before.starts.span
  ends_span : columns.ends.span=before.ends.span

noncomputable def scanGroupBoundaries {capacity k l : ℕ} (length : ℕ)
    {live : List (ScalarSpan capacity)}
    (first : RetainedScalarArray capacity (Fin k) length) (first_owned : ScalarArrayOwnership live first)
    (second : RetainedScalarArray capacity (Fin l) length) (second_owned : ScalarArrayOwnership live second)
    (cursor : ℕ) (group : Fin length) (hg : group.val<cursor)
    (previousFirst : Fin k) (previousSecond : Fin l)
    (columns : GroupBoundaryColumns capacity length live)
    (firstStarts : first.span.Disjoint columns.starts.span) (firstEnds : first.span.Disjoint columns.ends.span)
    (secondStarts : second.span.Disjoint columns.starts.span) (secondEnds : second.span.Disjoint columns.ends.span) :
    Comp (GroupBoundaryRun columns) :=by
  let tested:=Comp.emit .wordCmp (decide (cursor<length))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (GroupBoundaryRun columns) :=if h : branch.val=true then by
      have hc : cursor<length :=of_decide_eq_true h
      let currentFirst:=readRetainedScalar first first_owned ⟨cursor,hc⟩
      let currentSecond:=readRetainedScalar second second_owned ⟨cursor,hc⟩
      let equalFirst:=Comp.emit .wordCmp (decide (currentFirst.val.val=previousFirst.val))
      let equalSecond:=Comp.emit .wordCmp (decide (currentSecond.val.val=previousSecond.val))
      let same:=Comp.emit .wordBit (equalFirst.val&&equalSecond.val)
      let updated:=updateGroupBoundary columns cursor hc group hg same.val
      let next:=Comp.emit .wordAdd (cursor+1)
      let tail:=scanGroupBoundaries length first first_owned second second_owned next.val updated.val.group
        updated.val.group_before currentFirst.val currentSecond.val updated.val.columns
        (by rw [updated.val.starts_span];exact firstStarts) (by rw [updated.val.ends_span];exact firstEnds)
        (by rw [updated.val.starts_span];exact secondStarts) (by rw [updated.val.ends_span];exact secondEnds)
      exact {
        val := {
          columns:=tail.val.columns
          count:=tail.val.count
          starts_span:=tail.val.starts_span.trans updated.val.starts_span
          ends_span:=tail.val.ends_span.trans updated.val.ends_span }
        trace:=currentFirst.trace++currentSecond.trace++equalFirst.trace++equalSecond.trace++same.trace++
          updated.trace++next.trace++[.call]++tail.trace }
    else by
      let closed:=writeRetainedScalar columns.ends columns.ends_owned group length
      let count:=Comp.emit .wordAdd (group.val+1)
      let result : GroupBoundaryColumns capacity length live := {
        starts:=columns.starts
        ends:=closed.val
        starts_owned:=columns.starts_owned
        ends_owned:=writeRetainedScalar_owned _ _ _ _
        separate:=by rw [writeRetainedScalar_span];exact columns.separate }
      exact {
        val := {
          columns:=result
          count:=⟨count.val,by change group.val+1<length+1;have:=group.isLt;omega⟩
          starts_span:=rfl
          ends_span:=writeRetainedScalar_span columns.ends columns.ends_owned group length }
        trace:=closed.trace++count.trace }
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}
termination_by length-cursor
decreasing_by
  simp_all only [Comp.emit_val]
  omega

theorem scanGroupBoundaries_cost {capacity k l : ℕ} (length : ℕ) {live : List (ScalarSpan capacity)}
    (first : RetainedScalarArray capacity (Fin k) length) (first_owned : ScalarArrayOwnership live first)
    (second : RetainedScalarArray capacity (Fin l) length) (second_owned : ScalarArrayOwnership live second)
    (cursor : ℕ) (group : Fin length) (hg : group.val<cursor)
    (previousFirst : Fin k) (previousSecond : Fin l)
    (columns : GroupBoundaryColumns capacity length live)
    (firstStarts : first.span.Disjoint columns.starts.span) (firstEnds : first.span.Disjoint columns.ends.span)
    (secondStarts : second.span.Disjoint columns.starts.span) (secondEnds : second.span.Disjoint columns.ends.span) :
    (scanGroupBoundaries length first first_owned second second_owned cursor group hg previousFirst previousSecond
      columns firstStarts firstEnds secondStarts secondEnds).cost≤25*(length-cursor)+7 :=by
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
          updated.val.columns fs fe ss se rfl
        have hf:=readRetainedScalar_cost first first_owned index
        have hs:=readRetainedScalar_cost second second_owned index
        have hu:=updateGroupBoundary_cost columns cursor hc group hg same
        rw [scanGroupBoundaries]
        simp only [Comp.emit_val,hc,decide_true,↓reduceDIte,Comp.cost,List.length_append,
          Comp.emit,List.length_cons,List.length_nil]
        simp only [Comp.cost] at ht hf hs hu
        dsimp only [index,cf,cs,same,updated] at ht hf hs hu
        omega
      · rw [scanGroupBoundaries]
        simp only [Comp.emit_val,hc,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.cost,List.length_append]
        have hw:=writeRetainedScalar_cost columns.ends columns.ends_owned group length
        simp only [Comp.cost] at hw
        simp only [Comp.emit,List.length_cons,List.length_nil]
        omega

end SSSP.Primitives
