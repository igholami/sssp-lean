import SSSP.Routing.RetainedRoutingMergeInitialization

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

private theorem invokedGenerated_cost {capacity n : ℕ} {α : Type} (kind : ScalarCell α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+n≤capacity) (build : Fin n→Comp α)
    (body : ∀i,(build i).cost≤1) :
    (Comp.invoke fun _=>generateRetainedScalarArray kind before live bounded disjoint n space build).cost≤10*n+16 :=by
  have h:=generateRetainedScalarArray_cost kind before live bounded disjoint n space build 1 body
  rw [Comp.invoke_cost]
  omega

 theorem buildRoutingMergeColumns_cost {capacity : ℕ} (r : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity) :
    (buildRoutingMergeColumns r before live bounded disjoint space).cost≤130*r+165 :=by
  let initial:=Comp.invoke fun _=>buildRetainedRoutingUF r before live bounded disjoint (by omega)
  let nodeCount:=Comp.emit .wordAdd (r+r)
  have nodeCountEq : nodeCount.val=2*r :=by change r+r=2*r;omega
  let roots:=Comp.invoke fun _=>generateRetainedScalarArray (.index (2*r)) initial.val.after _
    initial.val.bounded initial.val.state.tailsOwned.2 r
    (by have c:=initial.val.cursor_eq;omega)
    (fun i=>Comp.emit .wordAdd (⟨i.val,by omega⟩ : Fin (2*r)))
  let parents:=Comp.invoke fun _=>generateRetainedScalarArray .word roots.val.after _
    roots.val.live_bounded roots.val.owned.2 nodeCount.val
    (by have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;omega)
    (fun _=>Comp.pure (0:ℕ))
  let weights:=Comp.invoke fun _=>generateRetainedScalarArray .real parents.val.after _
    parents.val.live_bounded parents.val.owned.2 nodeCount.val
    (by have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;have b:=parents.val.after_cursor;omega)
    (fun _=>Comp.pure (0:ℝ))
  let bands:=Comp.invoke fun _=>generateRetainedScalarArray .word weights.val.after _
    weights.val.live_bounded weights.val.owned.2 nodeCount.val
    (by have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;have b:=parents.val.after_cursor
        have w:=weights.val.after_cursor;omega) (fun _=>Comp.pure (0:ℕ))
  let selected:=Comp.invoke fun _=>generateRetainedScalarArray .word bands.val.after _
    bands.val.live_bounded bands.val.owned.2 r
    (by have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;have b:=parents.val.after_cursor
        have w:=weights.val.after_cursor;have d:=bands.val.after_cursor;omega) (fun _=>Comp.pure (0:ℕ))
  have hi : initial.cost≤50*r+82 :=by
    have h:=buildRetainedRoutingUF_cost r before live bounded disjoint (by omega)
    dsimp only [initial]
    rw [Comp.invoke_cost]
    omega
  have hr : roots.cost≤10*r+16 :=by
    apply invokedGenerated_cost
    intro i
    simp only [Comp.emit_cost]
    omega
  have hp : parents.cost≤10*nodeCount.val+16 :=by
    apply invokedGenerated_cost
    intro i
    simp only [Comp.pure_cost]
    omega
  have hw : weights.cost≤10*nodeCount.val+16 :=by
    apply invokedGenerated_cost
    intro i
    simp only [Comp.pure_cost]
    omega
  have hb : bands.cost≤10*nodeCount.val+16 :=by
    apply invokedGenerated_cost
    intro i
    simp only [Comp.pure_cost]
    omega
  have hs : selected.cost≤10*r+16 :=by
    apply invokedGenerated_cost
    intro i
    simp only [Comp.pure_cost]
    omega
  have total : (buildRoutingMergeColumns r before live bounded disjoint space).cost=
      initial.cost+roots.cost+parents.cost+weights.cost+bands.cost+selected.cost+3 :=by
    unfold buildRoutingMergeColumns
    dsimp only [initial,nodeCount,roots,parents,weights,bands,selected,Comp.invoke_val,Comp.emit_val]
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    omega
  rw [total]
  omega

end SSSP.Routing
