import SSSP.Primitives.RetainedPairKeyColumns
import SSSP.Primitives.RetainedGroupBoundaryScan
import SSSP.Primitives.RetainedScalarInitialization

/-! All six retained columns for handle grouping share one caller-owned arena.
The two mutable boundary columns are separate from both sorted-row key columns.
Every allocation extends, rather than resets, the live inventory. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedGroupBuffers {capacity : ℕ} (p n k l : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  keys : RetainedPairKeyColumns p n k l before live
  starts : RetainedScalarAllocation ℕ n keys.after keys.inventory
  ends : RetainedScalarAllocation ℕ n starts.after (starts.table.span::keys.inventory)

namespace RetainedGroupBuffers
variable {capacity p n k l : ℕ} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
def after (out : RetainedGroupBuffers p n k l before live) : ScalarArena capacity :=out.ends.after
def inventory (out : RetainedGroupBuffers p n k l before live) : List (ScalarSpan capacity) :=
  out.ends.table.span::out.starts.table.span::out.keys.inventory

theorem first_owned (out : RetainedGroupBuffers p n k l before live) :
    ScalarArrayOwnership out.inventory out.keys.first.table :=
  out.ends.preserveOwnership out.keys.first.table (out.starts.preserveOwnership out.keys.first.table out.keys.first_owned)
theorem second_owned (out : RetainedGroupBuffers p n k l before live) :
    ScalarArrayOwnership out.inventory out.keys.second.table :=
  out.ends.preserveOwnership out.keys.second.table (out.starts.preserveOwnership out.keys.second.table out.keys.second.owned)
theorem order_owned (out : RetainedGroupBuffers p n k l before live) :
    ScalarArrayOwnership out.inventory out.keys.sorted.output :=
  out.ends.preserveOwnership out.keys.sorted.output (out.starts.preserveOwnership out.keys.sorted.output out.keys.order_owned)

def columns (out : RetainedGroupBuffers p n k l before live) : GroupBoundaryColumns capacity n out.inventory := {
  starts:=out.starts.table
  ends:=out.ends.table
  starts_owned:=out.ends.preserveOwnership out.starts.table out.starts.owned
  ends_owned:=out.ends.owned
  separate:=Or.inl (out.ends.old_before _ (by simp)) }

theorem firstStarts (out : RetainedGroupBuffers p n k l before live) :
    out.keys.first.table.span.Disjoint out.columns.starts.span :=
  Or.inl (out.starts.old_before _ out.keys.first_owned.1)
theorem firstEnds (out : RetainedGroupBuffers p n k l before live) :
    out.keys.first.table.span.Disjoint out.columns.ends.span :=
  Or.inl (out.ends.old_before _ (List.mem_cons_of_mem _ out.keys.first_owned.1))
theorem secondStarts (out : RetainedGroupBuffers p n k l before live) :
    out.keys.second.table.span.Disjoint out.columns.starts.span :=
  Or.inl (out.starts.old_before _ out.keys.second.owned.1)
theorem secondEnds (out : RetainedGroupBuffers p n k l before live) :
    out.keys.second.table.span.Disjoint out.columns.ends.span :=
  Or.inl (out.ends.old_before _ (List.mem_cons_of_mem _ out.keys.second.owned.1))

theorem bounded (out : RetainedGroupBuffers p n k l before live) :
    ∀span∈out.inventory,span.limit≤out.after.cursor :=out.ends.live_bounded

theorem cursor_value (out : RetainedGroupBuffers p n k l before live) :
    out.after.cursor=before.cursor+6*(n+3) :=by
  have h1:=out.keys.cursor_value
  have h2:=out.starts.after_cursor
  have h3:=out.ends.after_cursor
  change out.ends.after.cursor=_
  omega
end RetainedGroupBuffers

noncomputable def allocateRetainedGroupBuffers {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+8*length+firstCount+secondCount+64≤capacity) :
    Comp (RetainedGroupBuffers p length firstCount secondCount before live) :=by
  let keys:=Comp.invoke fun _=>retainPairKeyColumns length firstCount secondCount before live bounded disjoint
    input input_owned readFirst readSecond (by omega)
  let starts:=Comp.invoke fun _=>initializeRetainedScalarArray .word 0 keys.val.after keys.val.inventory
    keys.val.bounded keys.val.second.owned.2 length (by have hs:=keys.val.cursor_value;omega)
  let ends:=Comp.invoke fun _=>initializeRetainedScalarArray .word 0 starts.val.after
    (starts.val.table.span::keys.val.inventory) starts.val.live_bounded starts.val.owned.2 length
    (by have hs:=keys.val.cursor_value;have hf:=starts.val.after_cursor;omega)
  exact {val:=⟨keys.val,starts.val,ends.val⟩,trace:=keys.trace++starts.trace++ends.trace}


theorem allocateRetainedGroupBuffers_cost {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+8*length+firstCount+secondCount+64≤capacity)
    (BFirst BSecond : ℕ) (firstBound : ∀h,(readFirst h).cost≤BFirst) (secondBound : ∀h,(readSecond h).cost≤BSecond) :
    (allocateRetainedGroupBuffers length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).cost≤
      (2*(BFirst+BSecond)+152)*length+19*(firstCount+secondCount)+228 :=by
  have hk:=retainPairKeyColumns_cost length firstCount secondCount before live bounded disjoint input input_owned
    readFirst readSecond (by omega) BFirst BSecond firstBound secondBound
  have initBound : ∀(cursor : ScalarArena capacity) (inventory : List (ScalarSpan capacity))
      (bounded : ∀span∈inventory,span.limit≤cursor.cursor) (disjoint : inventory.Pairwise ScalarSpan.Disjoint)
      (room : cursor.cursor+3+length≤capacity),
      (initializeRetainedScalarArray .word 0 cursor inventory bounded disjoint length room).cost=8*length+15 :=by
    intro cursor inventory bounded disjoint room
    exact initializeRetainedScalarArray_cost .word 0 cursor inventory bounded disjoint length room
  unfold allocateRetainedGroupBuffers
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at hk initBound
  simp only [Nat.add_mul,Nat.mul_add] at hk initBound ⊢
  grind only

end SSSP.Primitives
