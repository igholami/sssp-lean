import SSSP.Routing.RetainedRoutingThresholdCostTight
import SSSP.Routing.RetainedRoutingUFPassAnalysis

/-! A quotient contraction advances the retained selected-edge cursor and then
executes unions on precisely that newly crossed index interval. This fixed
register bundle retains only the current UF columns and cursor. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingContractionState (capacity r count : ℕ) (live : List (ScalarSpan capacity)) where
  current : RoutingUFColumns capacity r live
  cursor : ℕ
  cursor_le : cursor≤count

 def beginRoutingContraction {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (current : RoutingUFColumns capacity r live) : Comp (RoutingContractionState capacity r count live) :=
  let cursor:=Comp.emit .wordAdd (0+0)
  ⟨{current:=current,cursor:=cursor.val,cursor_le:=by change 0≤count;omega},cursor.trace⟩

 theorem beginRoutingContraction_cursor {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (current : RoutingUFColumns capacity r live) :
    (beginRoutingContraction (count:=count) current).val.cursor=0 :=rfl

 theorem beginRoutingContraction_cost {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (current : RoutingUFColumns capacity r live) :
    (beginRoutingContraction (count:=count) current).cost=1 :=rfl

noncomputable def contractRoutingBelow {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (sizeWord : ℕ) (size_eq : sizeWord=count)
    (readWeight : Fin count→Comp ℝ) (readEdge : Fin count→Comp (Fin r×Fin r))
    (exponent : ℕ) (lower : ℝ) (previous : RoutingContractionState capacity r count live) :
    Comp (RoutingContractionState capacity r count live) :=by
  let stop:=Comp.invoke fun _=>scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le
  have bounds:=scanRoutingBelowCursor_bounds sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le
  let crossed:=Comp.emit .wordSub (stop.val-previous.cursor)
  let united:=Comp.invoke fun _=>runRetainedRoutingUFPass readEdge crossed.val previous.cursor
    (by change previous.cursor+(stop.val-previous.cursor)≤count;change previous.cursor≤stop.val ∧ stop.val≤count at bounds;omega)
    previous.current
  exact ⟨{current:=united.val,cursor:=stop.val,cursor_le:=bounds.2},stop.trace++crossed.trace++united.trace⟩

 theorem contractRoutingBelow_cursor {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (sizeWord : ℕ) (size_eq : sizeWord=count)
    (readWeight : Fin count→Comp ℝ) (readEdge : Fin count→Comp (Fin r×Fin r))
    (exponent : ℕ) (lower : ℝ) (previous : RoutingContractionState capacity r count live) :
    (contractRoutingBelow sizeWord size_eq readWeight readEdge exponent lower previous).val.cursor=
      (scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le).val :=rfl

 theorem contractRoutingBelow_current {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (sizeWord : ℕ) (size_eq : sizeWord=count)
    (readWeight : Fin count→Comp ℝ) (readEdge : Fin count→Comp (Fin r×Fin r))
    (exponent : ℕ) (lower : ℝ) (previous : RoutingContractionState capacity r count live) :
    let stop:=(scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le).val
    (contractRoutingBelow sizeWord size_eq readWeight readEdge exponent lower previous).val.current=
      (runRetainedRoutingUFPass readEdge (stop-previous.cursor) previous.cursor (by
        have bound:=scanRoutingBelowCursor_bounds sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le
        omega) previous.current).val :=rfl

 theorem contractRoutingBelow_cost {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (sizeWord : ℕ) (size_eq : sizeWord=count)
    (readWeight : Fin count→Comp ℝ) (readEdge : Fin count→Comp (Fin r×Fin r))
    (exponent : ℕ) (lower : ℝ) (previous : RoutingContractionState capacity r count live) :
    let scan:=scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le
    (contractRoutingBelow sizeWord size_eq readWeight readEdge exponent lower previous).cost=
      scan.cost+(runRetainedRoutingUFPass readEdge (scan.val-previous.cursor) previous.cursor (by
        have bound:=scanRoutingBelowCursor_bounds sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le
        dsimp only [scan]
        omega) previous.current).cost+3 :=by
  unfold contractRoutingBelow
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,Comp.emit,
    Comp.invoke_val]
  omega

 theorem contractRoutingBelow_analysis {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (sizeWord : ℕ) (size_eq : sizeWord=count)
    (readWeight : Fin count→Comp ℝ) (readEdge : Fin count→Comp (Fin r×Fin r))
    (exponent : ℕ) (lower : ℝ) (previous : RoutingContractionState capacity r count live)
    (W E : ℕ) (weightCost : ∀i,(readWeight i).cost≤W) (edgeCost : ∀i,(readEdge i).cost≤E)
    (reference : SmallLargeUF r) (edges : Finset (Sym2 (Fin r)))
    (refines : previous.current.Refines reference) (invariant : SLInv edges reference) :
    let stop:=(scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le).val
    ∃next : SmallLargeUF r,
      SLInv (routingUFPassEdges readEdge (stop-previous.cursor) previous.cursor (by
        have bound:=scanRoutingBelowCursor_bounds sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le
        omega) edges) next ∧
      (contractRoutingBelow sizeWord size_eq readWeight readEdge exponent lower previous).val.current.Refines next ∧
      (contractRoutingBelow sizeWord size_eq readWeight readEdge exponent lower previous).cost+16*slPotential next≤
        (W+5*exponent+12)*(stop-previous.cursor+1)+(E+63)*(stop-previous.cursor)+16*slPotential reference+9 :=by
  dsimp only
  let scan:=scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le
  have bound:=scanRoutingBelowCursor_bounds sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le
  have crosses : previous.cursor+(scan.val-previous.cursor)≤count :=by dsimp only [scan];omega
  obtain ⟨next,nextInv,nextRefines,nextCost⟩:=runRetainedRoutingUFPass_analysis readEdge E edgeCost
    (scan.val-previous.cursor) previous.cursor crosses previous.current reference edges refines invariant
  have scanCost:=scanRoutingBelowCursor_cost_removed sizeWord size_eq readWeight exponent lower previous.cursor previous.cursor_le W weightCost
  refine ⟨next,nextInv,?_,?_⟩
  · rw [contractRoutingBelow_current]
    exact nextRefines
  · rw [contractRoutingBelow_cost]
    change scan.cost+_+3+16*slPotential next≤_
    change scan.cost≤_ at scanCost
    dsimp only [scan] at nextCost scanCost ⊢
    omega

end SSSP.Routing
