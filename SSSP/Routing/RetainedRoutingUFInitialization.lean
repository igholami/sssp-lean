import SSSP.Routing.RetainedRoutingUF

/-! Singleton routing UF is built into five actual disjoint scalar columns.
The returned frame retains only current columns and immutable span receipts. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedRoutingUFAllocation {capacity : ℕ} (r : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  compSpan : ScalarSpan capacity
  nextSpan : ScalarSpan capacity
  sizeSpan : ScalarSpan capacity
  headSpan : ScalarSpan capacity
  tailSpan : ScalarSpan capacity
  after : ScalarArena capacity
  state : RetainedRoutingUF r (slInit r) (tailSpan::headSpan::sizeSpan::nextSpan::compSpan::live)
  state_spans : [state.tails.span,state.heads.span,state.sizes.span,state.next.span,state.comp.span]=
    [tailSpan,headSpan,sizeSpan,nextSpan,compSpan]
  bounded : ∀span∈tailSpan::headSpan::sizeSpan::nextSpan::compSpan::live,span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+15+5*r

noncomputable def buildRetainedRoutingUF {capacity : ℕ} (r : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+15+5*r≤capacity) : Comp (RetainedRoutingUFAllocation r before live) :=by
  let comp:=Comp.invoke fun _=>generateRetainedScalarArray (.index r) before live bounded disjoint r
    (by omega) (fun i=>Comp.emit .wordAdd i)
  let next:=Comp.invoke fun _=>generateRetainedScalarArray (.index r) comp.val.after
    (comp.val.table.span::live) comp.val.live_bounded comp.val.owned.2 r
    (by have:=comp.val.after_cursor;omega) (fun i=>Comp.emit .wordAdd i)
  let sizes:=Comp.invoke fun _=>generateRetainedScalarArray .word next.val.after
    (next.val.table.span::comp.val.table.span::live) next.val.live_bounded next.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;omega) (fun _=>Comp.emit .wordAdd (1:ℕ))
  let heads:=Comp.invoke fun _=>generateRetainedScalarArray (.index r) sizes.val.after
    (sizes.val.table.span::next.val.table.span::comp.val.table.span::live) sizes.val.live_bounded sizes.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;have s:=sizes.val.after_cursor;omega)
    (fun i=>Comp.emit .wordAdd i)
  let tails:=Comp.invoke fun _=>generateRetainedScalarArray (.index r) heads.val.after
    (heads.val.table.span::sizes.val.table.span::next.val.table.span::comp.val.table.span::live)
    heads.val.live_bounded heads.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;have s:=sizes.val.after_cursor;have h:=heads.val.after_cursor;omega)
    (fun i=>Comp.emit .wordAdd i)
  let count:=Comp.emit .wordAdd (r+0)
  have compAt : ∀i : Fin r,comp.val.table.cells[i.val]'(by rw [comp.val.table.size_eq];exact i.isLt)=i :=by
    intro i
    exact generateRetainedScalarArray_at (.index r) before live bounded disjoint r _ (fun i=>Comp.emit .wordAdd i) i
  have nextAt : ∀i : Fin r,next.val.table.cells[i.val]'(by rw [next.val.table.size_eq];exact i.isLt)=i :=by
    intro i
    exact generateRetainedScalarArray_at (.index r) comp.val.after _ comp.val.live_bounded comp.val.owned.2 r _
      (fun i=>Comp.emit .wordAdd i) i
  have sizeAt : ∀i : Fin r,sizes.val.table.cells[i.val]'(by rw [sizes.val.table.size_eq];exact i.isLt)=1 :=by
    intro i
    exact generateRetainedScalarArray_at .word next.val.after _ next.val.live_bounded next.val.owned.2 r _
      (fun _=>Comp.emit .wordAdd (1:ℕ)) i
  have headAt : ∀i : Fin r,heads.val.table.cells[i.val]'(by rw [heads.val.table.size_eq];exact i.isLt)=i :=by
    intro i
    exact generateRetainedScalarArray_at (.index r) sizes.val.after _ sizes.val.live_bounded sizes.val.owned.2 r _
      (fun i=>Comp.emit .wordAdd i) i
  have tailAt : ∀i : Fin r,tails.val.table.cells[i.val]'(by rw [tails.val.table.size_eq];exact i.isLt)=i :=by
    intro i
    exact generateRetainedScalarArray_at (.index r) heads.val.after _ heads.val.live_bounded heads.val.owned.2 r _
      (fun i=>Comp.emit .wordAdd i) i
  let state : RetainedRoutingUF r (slInit r)
      (tails.val.table.span::heads.val.table.span::sizes.val.table.span::next.val.table.span::comp.val.table.span::live):={
    comp:=comp.val.table
    next:=next.val.table
    sizes:=sizes.val.table
    heads:=heads.val.table
    tails:=tails.val.table
    compOwned:=tails.val.preserveOwnership _ (heads.val.preserveOwnership _ (sizes.val.preserveOwnership _
      (next.val.preserveOwnership _ comp.val.owned)))
    nextOwned:=tails.val.preserveOwnership _ (heads.val.preserveOwnership _ (sizes.val.preserveOwnership _ next.val.owned))
    sizesOwned:=tails.val.preserveOwnership _ (heads.val.preserveOwnership _ sizes.val.owned)
    headsOwned:=tails.val.preserveOwnership _ heads.val.owned
    tailsOwned:=tails.val.owned
    separate:=tails.val.owned.2.sublist (List.sublist_append_left _ live)
    numComps:=count.val
    numComps_eq:=rfl
    comp_eq:=compAt
    size_eq:=by intro i;simpa only [slInit,List.length_singleton] using sizeAt i
    head_eq:=by
      intro i
      simpa only [slInit,List.head?_cons,List.length_singleton,Nat.one_ne_zero,↓reduceIte] using congrArg some (headAt i).symm
    tail_eq:=by
      intro i
      simpa only [slInit,List.getLast?_singleton,List.length_singleton,Nat.one_ne_zero,↓reduceIte] using congrArg some (tailAt i).symm
    links:=by intro i;simpa only [slInit,RoutingUFLinks] using nextAt i }
  exact ⟨{
    compSpan:=comp.val.table.span
    nextSpan:=next.val.table.span
    sizeSpan:=sizes.val.table.span
    headSpan:=heads.val.table.span
    tailSpan:=tails.val.table.span
    after:=tails.val.after
    state:=state
    state_spans:=rfl
    bounded:=tails.val.live_bounded
    cursor_eq:=by
      have c:=comp.val.after_cursor
      have nx:=next.val.after_cursor
      have s:=sizes.val.after_cursor
      have h:=heads.val.after_cursor
      have t:=tails.val.after_cursor
      omega },comp.trace++next.trace++sizes.trace++heads.trace++tails.trace++count.trace⟩

end SSSP.Routing
