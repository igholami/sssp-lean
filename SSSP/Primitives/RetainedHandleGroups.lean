import SSSP.Primitives.RetainedGroupBuffers

/-! Indexed equal-pair groups. The only runtime group representation is a
retained start/end table and an actual returned group-count word. Lists used
by specification lemmas are not reconstructed by this implementation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def scanRetainedGroupBuffers {capacity p k l : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (length : ℕ) (out : RetainedGroupBuffers p length k l before live) :
    Comp (GroupBoundaryRun out.columns) :=by
  let tested:=Comp.emit .wordCmp (decide (length=0))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (GroupBoundaryRun out.columns) :=if h : branch.val=true then
      Comp.pure {columns:=out.columns,count:=⟨0,by omega⟩,starts_span:=rfl,ends_span:=rfl}
    else by
      have hn : 0<length :=by
        have h0 : length≠0 :=by
          intro h0
          exact h (by simp [branch,tested,h0])
        omega
      let zero:=Comp.emit .wordAdd (0+0)
      let row : Fin length:=⟨zero.val,by change 0<length;exact hn⟩
      let first:=readRetainedScalar out.keys.first.table out.first_owned row
      let second:=readRetainedScalar out.keys.second.table out.second_owned row
      let written:=writeRetainedScalar out.starts.table out.columns.starts_owned row zero.val
      let columns : GroupBoundaryColumns capacity length out.inventory := {
        starts:=written.val
        ends:=out.ends.table
        starts_owned:=writeRetainedScalar_owned _ _ _ _
        ends_owned:=out.ends.owned
        separate:=by rw [writeRetainedScalar_span];exact out.columns.separate }
      let cursor:=Comp.emit .wordAdd (zero.val+1)
      let tail:=Comp.invoke fun _=>scanGroupBoundaries length out.keys.first.table out.first_owned
        out.keys.second.table out.second_owned cursor.val row (by change 0<0+1;omega)
        first.val second.val columns
        (by rw [writeRetainedScalar_span];exact out.firstStarts) out.firstEnds
        (by rw [writeRetainedScalar_span];exact out.secondStarts) out.secondEnds
      exact {
        val:={
          columns:=tail.val.columns
          count:=tail.val.count
          starts_span:=tail.val.starts_span.trans (writeRetainedScalar_span out.starts.table out.columns.starts_owned row zero.val)
          ends_span:=tail.val.ends_span }
        trace:=zero.trace++first.trace++second.trace++written.trace++cursor.trace++tail.trace }
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}


theorem scanRetainedGroupBuffers_cost {capacity p k l : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (length : ℕ) (out : RetainedGroupBuffers p length k l before live) :
    (scanRetainedGroupBuffers length out).cost≤25*length+25 :=by
  have bound : ∀(cursor : ℕ) (group : Fin length) (hg : group.val<cursor)
      (pf : Fin k) (ps : Fin l) (columns : GroupBoundaryColumns capacity length out.inventory)
      (fs : out.keys.first.table.span.Disjoint columns.starts.span)
      (fe : out.keys.first.table.span.Disjoint columns.ends.span)
      (ss : out.keys.second.table.span.Disjoint columns.starts.span)
      (se : out.keys.second.table.span.Disjoint columns.ends.span),
      (scanGroupBoundaries length out.keys.first.table out.first_owned out.keys.second.table out.second_owned
        cursor group hg pf ps columns fs fe ss se).cost≤25*(length-cursor)+7 :=by
    intro cursor group hg pf ps columns fs fe ss se
    exact scanGroupBoundaries_cost length _ _ _ _ cursor group hg pf ps columns fs fe ss se
  by_cases hz : length=0
  · unfold scanRetainedGroupBuffers
    simp only [hz,decide_true,Comp.emit_val,↓reduceDIte,Comp.cost,Comp.pure,
      List.length_append,Comp.emit,List.length_cons,List.length_nil]
    omega
  · have hf:=readRetainedScalar_cost out.keys.first.table out.first_owned (⟨0,by omega⟩ : Fin length)
    have hs:=readRetainedScalar_cost out.keys.second.table out.second_owned (⟨0,by omega⟩ : Fin length)
    have hw:=writeRetainedScalar_cost out.starts.table out.columns.starts_owned (⟨0,by omega⟩ : Fin length) 0
    unfold scanRetainedGroupBuffers
    simp only [hz,decide_false,Comp.emit_val,Bool.false_eq_true,↓reduceDIte,Comp.cost,
      List.length_append,Comp.emit,List.length_cons,List.length_nil,Comp.invoke_trace]
    simp only [Comp.cost] at bound hf hs hw
    grind only

structure RetainedHandleGroups {capacity : ℕ} (p n k l : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  keys : RetainedPairKeyColumns p n k l before live
  starts : RetainedScalarArray capacity ℕ n
  ends : RetainedScalarArray capacity ℕ n
  after : ScalarArena capacity
  count : Fin (n+1)
  startsOwned : ScalarArrayOwnership (ends.span::starts.span::keys.inventory) starts
  endsOwned : ScalarArrayOwnership (ends.span::starts.span::keys.inventory) ends
  bounded : ∀span∈(ends.span::starts.span::keys.inventory),span.limit≤after.cursor
  cursor_value : after.cursor=before.cursor+6*(n+3)


namespace RetainedHandleGroups
variable {capacity p n k l : ℕ} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
def inventory (out : RetainedHandleGroups p n k l before live) : List (ScalarSpan capacity) :=
  out.ends.span::out.starts.span::out.keys.inventory

def columns (out : RetainedHandleGroups p n k l before live) : GroupBoundaryColumns capacity n out.inventory := {
  starts:=out.starts
  ends:=out.ends
  starts_owned:=out.startsOwned
  ends_owned:=out.endsOwned
  separate:=by
    have hs:=(List.pairwise_cons.mp out.endsOwned.2).1 out.starts.span (List.mem_cons_self ..)
    rcases hs with hs|hs
    · exact Or.inr hs
    · exact Or.inl hs }

theorem order_owned (out : RetainedHandleGroups p n k l before live) :
    ScalarArrayOwnership out.inventory out.keys.sorted.output :=
  ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ out.keys.order_owned.1),out.endsOwned.2⟩


theorem preserveOwnership {α : Type} {m : ℕ} (out : RetainedHandleGroups p n k l before live)
    (old : RetainedScalarArray capacity α m) (permission : ScalarArrayOwnership live old) :
    ScalarArrayOwnership out.inventory old :=by
  refine ⟨?_,out.endsOwned.2⟩
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ permission.1)))))

@[inline] def readStart (out : RetainedHandleGroups p n k l before live) (group : Fin out.count.val) : Comp ℕ :=
  readRetainedScalar out.starts out.startsOwned ⟨group.val,by have:=out.count.isLt;have:=group.isLt;omega⟩
@[inline] def readEnd (out : RetainedHandleGroups p n k l before live) (group : Fin out.count.val) : Comp ℕ :=
  readRetainedScalar out.ends out.endsOwned ⟨group.val,by have:=out.count.isLt;have:=group.isLt;omega⟩

theorem readStart_cost (out : RetainedHandleGroups p n k l before live) (group : Fin out.count.val) :
    (out.readStart group).cost=4 :=readRetainedScalar_cost _ _ _
theorem readEnd_cost (out : RetainedHandleGroups p n k l before live) (group : Fin out.count.val) :
    (out.readEnd group).cost=4 :=readRetainedScalar_cost _ _ _
end RetainedHandleGroups

noncomputable def buildRetainedHandleGroups {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+8*length+firstCount+secondCount+64≤capacity) :
    Comp (RetainedHandleGroups p length firstCount secondCount before live) :=by
  let buffers:=Comp.invoke fun _=>allocateRetainedGroupBuffers length firstCount secondCount before live bounded disjoint
    input input_owned readFirst readSecond space
  let ranges:=Comp.invoke fun _=>scanRetainedGroupBuffers length buffers.val
  exact {
    val:={
      keys:=buffers.val.keys
      starts:=ranges.val.columns.starts
      ends:=ranges.val.columns.ends
      after:=buffers.val.after
      count:=ranges.val.count
      startsOwned:=by
        have hs:=ranges.val.columns.starts_owned
        simpa only [ranges.val.starts_span,ranges.val.ends_span,RetainedGroupBuffers.columns,
          RetainedGroupBuffers.inventory] using hs
      endsOwned:=by
        have hs:=ranges.val.columns.ends_owned
        simpa only [ranges.val.starts_span,ranges.val.ends_span,RetainedGroupBuffers.columns,
          RetainedGroupBuffers.inventory] using hs
      bounded:=by
        simpa only [ranges.val.starts_span,ranges.val.ends_span,RetainedGroupBuffers.columns,
          RetainedGroupBuffers.inventory] using buffers.val.bounded
      cursor_value:=buffers.val.cursor_value }
    trace:=buffers.trace++ranges.trace}


theorem buildRetainedHandleGroups_cost {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+8*length+firstCount+secondCount+64≤capacity)
    (BFirst BSecond : ℕ) (firstBound : ∀h,(readFirst h).cost≤BFirst) (secondBound : ∀h,(readSecond h).cost≤BSecond) :
    (buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).cost≤
      (2*(BFirst+BSecond)+177)*length+19*(firstCount+secondCount)+255 :=by
  have hb:=allocateRetainedGroupBuffers_cost length firstCount secondCount before live bounded disjoint input input_owned
    readFirst readSecond space BFirst BSecond firstBound secondBound
  have hs:=scanRetainedGroupBuffers_cost length
    (allocateRetainedGroupBuffers length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
  unfold buildRetainedHandleGroups
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,Comp.invoke_val,List.length_cons,List.length_nil]
  simp only [Comp.cost] at hb hs
  simp only [Nat.add_mul,Nat.mul_add] at hb hs ⊢
  omega

end SSSP.Primitives
