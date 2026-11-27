import SSSP.Primitives.RetainedCountingSort
import SSSP.Primitives.PairCountingSort

/-! Two actual stable scalar-handle counting sorts. Both returned columns remain
owned; only each sort's private bucket scratch is released. The key callbacks
are executed by the sorting kernels, never hidden behind pure getters. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedPairSortAllocation {capacity : ℕ} (p n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  secondary : RetainedSortAllocation p n before live
  primary : RetainedSortAllocation p n secondary.after (secondary.output.span::live)

namespace RetainedPairSortAllocation
variable {capacity p n : ℕ} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
def after (out : RetainedPairSortAllocation p n before live) : ScalarArena capacity :=out.primary.after
def output (out : RetainedPairSortAllocation p n before live) : RetainedScalarArray capacity (Fin p) n :=out.primary.output
def inventory (out : RetainedPairSortAllocation p n before live) : List (ScalarSpan capacity) :=
  out.primary.output.span::out.secondary.output.span::live

theorem owned (out : RetainedPairSortAllocation p n before live) : ScalarArrayOwnership out.inventory out.output :=
  out.primary.owned

theorem bounded (out : RetainedPairSortAllocation p n before live) :
    ∀span∈out.inventory,span.limit≤out.after.cursor :=by
  intro span member
  rcases List.mem_cons.mp member with same|old
  · subst span
    exact out.primary.cursor_eq.symm.le
  · have h:=out.primary.old_before span old
    have hp:=out.primary.output.span.payload_eq
    have hl:=out.primary.output.span.limit_eq
    change span.limit≤out.primary.after.cursor
    rw [out.primary.cursor_eq]
    omega

theorem cursor_value (out : RetainedPairSortAllocation p n before live) :
    out.after.cursor=before.cursor+2*(n+3) :=by
  have h2:=out.secondary.cursor_eq
  rw [out.secondary.output.span.limit_eq,out.secondary.output.span.payload_eq,
    out.secondary.header_eq,out.secondary.output.span_length_eq] at h2
  have h1:=out.primary.cursor_eq
  rw [out.primary.output.span.limit_eq,out.primary.output.span.payload_eq,
    out.primary.header_eq,out.primary.output.span_length_eq] at h1
  change out.primary.after.cursor=_
  omega
end RetainedPairSortAllocation

noncomputable def retainedPairSort {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+4*length+firstCount+secondCount+32≤capacity) :
    Comp (RetainedPairSortAllocation p length before live) :=by
  let secondary:=Comp.invoke fun _=>retainedCountingSort length secondCount before live bounded disjoint
    input input_owned readSecond (by omega)
  have secondCursor : secondary.val.after.cursor=before.cursor+3+length :=by
    rw [secondary.val.cursor_eq,secondary.val.output.span.limit_eq,secondary.val.output.span.payload_eq,
      secondary.val.header_eq,secondary.val.output.span_length_eq]
  have secondBounded : ∀span∈secondary.val.output.span::live,span.limit≤secondary.val.after.cursor :=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span
      exact secondary.val.cursor_eq.symm.le
    · have h:=bounded span old
      rw [secondCursor]
      omega
  let primary:=Comp.invoke fun _=>retainedCountingSort length firstCount secondary.val.after
    (secondary.val.output.span::live) secondBounded secondary.val.owned.2 secondary.val.output secondary.val.owned
    readFirst (by rw [secondCursor];omega)
  exact {val:=⟨secondary.val,primary.val⟩,trace:=secondary.trace++primary.trace}

theorem retainedPairSort_contents {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+4*length+firstCount+secondCount+32≤capacity) :
    (retainedPairSort length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val.output.cells.toList=
      (pairCountingSort (fun handle=>(readFirst handle).val) (fun handle=>(readSecond handle).val) input.cells.toList).val :=by
  unfold retainedPairSort RetainedPairSortAllocation.output
  simp only [Comp.invoke_val,retainedCountingSort_contents,pairCountingSort,Comp.bind_val']

theorem retainedPairSort_cost {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+4*length+firstCount+secondCount+32≤capacity)
    (BFirst BSecond : ℕ) (firstBound : ∀h,(readFirst h).cost≤BFirst) (secondBound : ∀h,(readSecond h).cost≤BSecond) :
    (retainedPairSort length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).cost≤
      (BFirst+BSecond+108)*length+19*(firstCount+secondCount)+162 :=by
  have hs:=retainedCountingSort_cost length secondCount before live bounded disjoint input input_owned readSecond
    (by omega) BSecond secondBound
  have boundFirst : ∀(cursor : ScalarArena capacity) (inventory : List (ScalarSpan capacity))
      (hb : ∀span∈inventory,span.limit≤cursor.cursor) (hd : inventory.Pairwise ScalarSpan.Disjoint)
      (src : RetainedScalarArray capacity (Fin p) length) (owned : ScalarArrayOwnership inventory src)
      (room : cursor.cursor+3+length+3+firstCount+3+length≤capacity),
      (retainedCountingSort length firstCount cursor inventory hb hd src owned readFirst room).cost≤
        (BFirst+54)*length+19*firstCount+80 :=by
    intro cursor inventory hb hd src owned room
    exact retainedCountingSort_cost length firstCount cursor inventory hb hd src owned readFirst room BFirst firstBound
  unfold retainedPairSort
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at hs boundFirst
  simp only [Nat.add_mul,Nat.mul_add] at hs boundFirst ⊢
  grind only

end SSSP.Primitives
