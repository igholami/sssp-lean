import SSSP.Primitives.RetainedPairSort
import SSSP.Primitives.RetainedScalarGeneration

/-! Retain both actual key values for every sorted row. The row handle is read
from the returned sorted array, and the selected key callback is invoked. The
second key column extends the same live arena, preserving both sorted columns
and the first key column. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def readSortedKey {capacity p n k : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin p) n) (permission : ScalarArrayOwnership live order)
    (readKey : Fin p→Comp (Fin k)) (row : Fin n) : Comp (Fin k) :=
  (readRetainedScalar order permission row).bind fun handle=>Comp.invoke fun _=>readKey handle

@[simp] theorem readSortedKey_val {capacity p n k : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin p) n) (permission : ScalarArrayOwnership live order)
    (readKey : Fin p→Comp (Fin k)) (row : Fin n) :
    (readSortedKey order permission readKey row).val=
      (readKey (readRetainedScalar order permission row).val).val :=rfl

theorem readSortedKey_cost {capacity p n k : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin p) n) (permission : ScalarArrayOwnership live order)
    (readKey : Fin p→Comp (Fin k)) (row : Fin n) :
    (readSortedKey order permission readKey row).cost=
      5+(readKey (readRetainedScalar order permission row).val).cost :=by
  unfold readSortedKey
  simp only [Comp.bind,Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  have h:=readRetainedScalar_cost order permission row
  simp only [Comp.cost] at h
  omega

structure RetainedPairKeyColumns {capacity : ℕ} (p n k l : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  sorted : RetainedPairSortAllocation p n before live
  first : RetainedScalarAllocation (Fin k) n sorted.after sorted.inventory
  second : RetainedScalarAllocation (Fin l) n first.after (first.table.span::sorted.inventory)

namespace RetainedPairKeyColumns
variable {capacity p n k l : ℕ} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
def after (out : RetainedPairKeyColumns p n k l before live) : ScalarArena capacity :=out.second.after
def inventory (out : RetainedPairKeyColumns p n k l before live) : List (ScalarSpan capacity) :=
  out.second.table.span::out.first.table.span::out.sorted.inventory

theorem bounded (out : RetainedPairKeyColumns p n k l before live) :
    ∀span∈out.inventory,span.limit≤out.after.cursor :=out.second.live_bounded

theorem first_owned (out : RetainedPairKeyColumns p n k l before live) :
    ScalarArrayOwnership out.inventory out.first.table :=out.second.preserveOwnership out.first.table out.first.owned

theorem order_owned (out : RetainedPairKeyColumns p n k l before live) :
    ScalarArrayOwnership out.inventory out.sorted.output :=
  out.second.preserveOwnership out.sorted.output (out.first.preserveOwnership out.sorted.output out.sorted.owned)

theorem cursor_value (out : RetainedPairKeyColumns p n k l before live) :
    out.after.cursor=before.cursor+4*(n+3) :=by
  have hs:=out.sorted.cursor_value
  have hf:=out.first.after_cursor
  have he:=out.second.after_cursor
  change out.second.after.cursor=_
  omega
end RetainedPairKeyColumns

noncomputable def retainPairKeyColumns {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+6*length+firstCount+secondCount+40≤capacity) :
    Comp (RetainedPairKeyColumns p length firstCount secondCount before live) :=by
  let sorted:=Comp.invoke fun _=>retainedPairSort length firstCount secondCount before live bounded disjoint
    input input_owned readFirst readSecond (by omega)
  let first:=Comp.invoke fun _=>generateRetainedScalarArray (.index firstCount) sorted.val.after sorted.val.inventory
    sorted.val.bounded sorted.val.owned.2 length (by have hs:=sorted.val.cursor_value;omega)
    (readSortedKey sorted.val.output sorted.val.owned readFirst)
  let second:=Comp.invoke fun _=>generateRetainedScalarArray (.index secondCount) first.val.after
    (first.val.table.span::sorted.val.inventory) first.val.live_bounded first.val.owned.2 length
    (by have hs:=sorted.val.cursor_value;have hf:=first.val.after_cursor;omega)
    (readSortedKey sorted.val.output (first.val.preserveOwnership sorted.val.output sorted.val.owned) readSecond)
  exact {val:=⟨sorted.val,first.val,second.val⟩,trace:=sorted.trace++first.trace++second.trace}


@[simp] theorem retainPairKeyColumns_first {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+6*length+firstCount+secondCount+40≤capacity) (i : Fin length) :
    let out:=(retainPairKeyColumns length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    out.first.table.cells[i.val]'(by rw [out.first.table.size_eq];exact i.isLt)=
      (readFirst (readRetainedScalar out.sorted.output out.sorted.owned i).val).val :=by
  unfold retainPairKeyColumns
  simp only [Comp.invoke_val,generateRetainedScalarArray_at,readSortedKey_val] <;> rfl

@[simp] theorem retainPairKeyColumns_second {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+6*length+firstCount+secondCount+40≤capacity) (i : Fin length) :
    let out:=(retainPairKeyColumns length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    out.second.table.cells[i.val]'(by rw [out.second.table.size_eq];exact i.isLt)=
      (readSecond (readRetainedScalar out.sorted.output out.sorted.owned i).val).val :=by
  unfold retainPairKeyColumns
  simp only [Comp.invoke_val,generateRetainedScalarArray_at,readSortedKey_val] <;> rfl

theorem retainPairKeyColumns_cost {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+6*length+firstCount+secondCount+40≤capacity)
    (BFirst BSecond : ℕ) (firstBound : ∀h,(readFirst h).cost≤BFirst) (secondBound : ∀h,(readSecond h).cost≤BSecond) :
    (retainPairKeyColumns length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).cost≤
      (2*(BFirst+BSecond)+136)*length+19*(firstCount+secondCount)+195 :=by
  have hs:=retainedPairSort_cost length firstCount secondCount before live bounded disjoint input input_owned
    readFirst readSecond (by omega) BFirst BSecond firstBound secondBound
  have genBound : ∀(keyCount B : ℕ) (reader : Fin p→Comp (Fin keyCount))
      (hb : ∀h,(reader h).cost≤B) (cursor : ScalarArena capacity) (inventory : List (ScalarSpan capacity))
      (bounded : ∀span∈inventory,span.limit≤cursor.cursor) (disjoint : inventory.Pairwise ScalarSpan.Disjoint)
      (order : RetainedScalarArray capacity (Fin p) length) (owned : ScalarArrayOwnership inventory order)
      (room : cursor.cursor+3+length≤capacity),
      (generateRetainedScalarArray (.index keyCount) cursor inventory bounded disjoint length room
        (readSortedKey order owned reader)).cost≤(B+14)*length+15 :=by
    intro keyCount B reader hb cursor inventory bounded disjoint order owned room
    have h:=generateRetainedScalarArray_cost (.index keyCount) cursor inventory bounded disjoint length room
      (readSortedKey order owned reader) (B+5) (by intro i;rw [readSortedKey_cost];have:=hb (readRetainedScalar order owned i).val;omega)
    simpa only [show 9+(B+5)=B+14 by omega] using h
  have firstGeneration:=genBound firstCount BFirst readFirst firstBound
  have secondGeneration:=genBound secondCount BSecond readSecond secondBound
  clear genBound
  unfold retainPairKeyColumns
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at hs firstGeneration secondGeneration
  simp only [Nat.add_mul,Nat.mul_add] at hs firstGeneration secondGeneration ⊢
  grind only

end SSSP.Primitives
