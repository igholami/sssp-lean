import SSSP.Routing.RetainedRoutingUFInitialization

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem buildRetainedRoutingUF_cost {capacity : ℕ} (r : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+15+5*r≤capacity) :
    (buildRetainedRoutingUF r before live bounded disjoint space).cost≤50*r+81 :=by
  let comp:=generateRetainedScalarArray (.index r) before live bounded disjoint r
    (by omega) (fun i=>Comp.emit .wordAdd i)
  let next:=generateRetainedScalarArray (.index r) comp.val.after
    (comp.val.table.span::live) comp.val.live_bounded comp.val.owned.2 r
    (by have:=comp.val.after_cursor;omega) (fun i=>Comp.emit .wordAdd i)
  let sizes:=generateRetainedScalarArray .word next.val.after
    (next.val.table.span::comp.val.table.span::live) next.val.live_bounded next.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;omega) (fun _=>Comp.emit .wordAdd (1:ℕ))
  let heads:=generateRetainedScalarArray (.index r) sizes.val.after
    (sizes.val.table.span::next.val.table.span::comp.val.table.span::live) sizes.val.live_bounded sizes.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;have s:=sizes.val.after_cursor;omega)
    (fun i=>Comp.emit .wordAdd i)
  let tails:=generateRetainedScalarArray (.index r) heads.val.after
    (heads.val.table.span::sizes.val.table.span::next.val.table.span::comp.val.table.span::live)
    heads.val.live_bounded heads.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;have s:=sizes.val.after_cursor;have h:=heads.val.after_cursor;omega)
    (fun i=>Comp.emit .wordAdd i)
  have compCost:=generateRetainedScalarArray_cost (.index r) before live bounded disjoint r
    (by omega) (fun i=>Comp.emit .wordAdd i) 1 (fun _=>le_rfl)
  have nextCost:=generateRetainedScalarArray_cost (.index r) comp.val.after
    (comp.val.table.span::live) comp.val.live_bounded comp.val.owned.2 r
    (by have:=comp.val.after_cursor;omega) (fun i=>Comp.emit .wordAdd i) 1 (fun _=>le_rfl)
  have sizeCost:=generateRetainedScalarArray_cost .word next.val.after
    (next.val.table.span::comp.val.table.span::live) next.val.live_bounded next.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;omega) (fun _=>Comp.emit .wordAdd (1:ℕ)) 1 (fun _=>le_rfl)
  have headCost:=generateRetainedScalarArray_cost (.index r) sizes.val.after
    (sizes.val.table.span::next.val.table.span::comp.val.table.span::live) sizes.val.live_bounded sizes.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;have s:=sizes.val.after_cursor;omega)
    (fun i=>Comp.emit .wordAdd i) 1 (fun _=>le_rfl)
  have tailCost:=generateRetainedScalarArray_cost (.index r) heads.val.after
    (heads.val.table.span::sizes.val.table.span::next.val.table.span::comp.val.table.span::live)
    heads.val.live_bounded heads.val.owned.2 r
    (by have c:=comp.val.after_cursor;have nx:=next.val.after_cursor;have s:=sizes.val.after_cursor;have h:=heads.val.after_cursor;omega)
    (fun i=>Comp.emit .wordAdd i) 1 (fun _=>le_rfl)
  dsimp only [comp,next,sizes,heads] at nextCost sizeCost headCost tailCost
  have countTrace : (Comp.emit Op.wordAdd (r+0)).trace.length=1 :=rfl
  unfold buildRetainedRoutingUF
  simp only [Comp.invoke_val,Comp.cost,List.length_append,Comp.invoke_trace,countTrace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at compCost nextCost sizeCost headCost tailCost
  omega

end SSSP.Routing
