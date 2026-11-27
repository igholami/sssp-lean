import SSSP.Routing.RetainedRealMergePass

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem mergeRealPass_cost {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (cursor : ℕ) (cursorBound : cursor≤n)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span) (B : ℕ) (body : ∀row,(readWeight row).cost≤B) :
    (mergeRealPass source sourceOwned readWeight width positiveWidth cursor cursorBound target targetOwned apart).cost≤
      (2*B+38)*(n-cursor)+2 :=by
  by_cases done : cursor=n
  · rw [mergeRealPass]
    simp only [Comp.emit_val,done,decide_true,↓reduceDIte,Comp.cost,List.length_append,Comp.emit,
      List.length_cons,List.length_nil,Comp.pure]
    omega
  · have less : cursor<n :=by omega
    let mid:=addClamped cursor width n
    let stop:=addClamped mid.val.val width n
    have middle : cursor<mid.val.val ∧mid.val.val≤n :=by rw [addClamped_val];omega
    have endBounds : mid.val.val≤stop.val.val ∧stop.val.val≤n :=by have equal:=stop.val.property;omega
    let merged:=Comp.invoke fun _=>mergeRealRuns source sourceOwned readWeight cursor mid.val.val mid.val.val stop.val.val cursor
      (by omega) le_rfl (by omega) (by omega) (by omega) target targetOwned apart
    have nextOwned : ScalarArrayOwnership live merged.val.val :=by
      refine ⟨?_,targetOwned.2⟩
      rw [merged.val.property]
      exact targetOwned.1
    have nextApart : source.span.Disjoint merged.val.val.span :=by rw [merged.val.property];exact apart
    have tail:=mergeRealPass_cost source sourceOwned readWeight width positiveWidth stop.val.val endBounds.2
      merged.val.val nextOwned nextApart B body
    have mergedRaw:=mergeRealRuns_cost source sourceOwned readWeight cursor mid.val.val mid.val.val stop.val.val cursor
      (by omega) le_rfl (by omega) (by omega) (by omega) target targetOwned apart B body
    have segment : (mid.val.val-cursor)+(stop.val.val-mid.val.val)=stop.val.val-cursor :=by omega
    have mergedCost : merged.cost≤(2*B+26)*(stop.val.val-cursor)+3 :=by
      rw [Comp.invoke_cost]
      have rawBound : (mergeRealRuns source sourceOwned readWeight cursor mid.val.val mid.val.val stop.val.val cursor
          (by omega) le_rfl (by omega) (by omega) (by omega) target targetOwned apart).cost≤
          (2*B+26)*(stop.val.val-cursor)+2 :=by simpa only [segment] using mergedRaw
      omega
    have midCost:=addClamped_cost cursor width n
    have stopCost:=addClamped_cost mid.val.val width n
    have split : n-cursor=(stop.val.val-cursor)+(n-stop.val.val) :=by omega
    have coefficient : (2*B+38)*(stop.val.val-cursor)=
        (2*B+26)*(stop.val.val-cursor)+12*(stop.val.val-cursor) :=by ring
    have overhead : 12≤12*(stop.val.val-cursor) :=by
      have positive : 1≤stop.val.val-cursor :=by omega
      exact Nat.le_mul_of_pos_right 12 positive
    rw [mergeRealPass]
    simp only [Comp.emit_val,done,decide_false,Bool.false_eq_true,↓reduceDIte]
    rw [split,Nat.mul_add,coefficient]
    dsimp only [mid,stop,merged] at tail mergedCost stopCost
    dsimp only [mid,stop]
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Comp.invoke_trace,Comp.invoke_val]
    simp only [Comp.cost,Comp.invoke_val,Comp.invoke_trace,List.length_append,List.length_cons,List.length_nil] at tail mergedCost midCost stopCost
    dsimp only [mid,stop] at overhead
    omega
termination_by n-cursor
decreasing_by
  have first:=middle.1
  have second:=endBounds.1
  dsimp only [mid,stop] at first second
  omega

end SSSP.Routing
