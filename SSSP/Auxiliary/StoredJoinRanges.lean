import SSSP.Auxiliary.StoredJoinHandle
import SSSP.Primitives.RetainedScalarArray

/-! Join scans consume sorted one-word handles and retained group ranges.
The row accumulator is one bounded word: zero means absent, row+1 means present.
No compound Option record is copied as one cell. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary.StoredJoinRanges
open SSSP.Model SSSP.Primitives

@[inline] def selectRowCode {requests rows : ℕ} (entry : Fin (requests+rows))
    (found : Fin (rows+1)) : Comp (Fin (rows+1)) :=by
  let tested:=Comp.emit .wordCmp (decide (entry.val<rows))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (Fin (rows+1)) :=if h : branch.val=true then by
      have hr : entry.val<rows :=of_decide_eq_true h
      let copied:=Comp.emit .wordAdd (entry.val+1)
      exact {val:=⟨copied.val,by change entry.val+1<rows+1;omega⟩,trace:=copied.trace}
    else Comp.pure found
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}

theorem selectRowCode_val {requests rows : ℕ} (entry : Fin (requests+rows)) (found : Fin (rows+1)) :
    (selectRowCode entry found).val=
      if h : entry.val<rows then ⟨entry.val+1,by omega⟩ else found :=by
  by_cases h : entry.val<rows <;> simp [selectRowCode,h,Comp.emit_val,Comp.pure_val]

theorem selectRowCode_cost {requests rows : ℕ} (entry : Fin (requests+rows)) (found : Fin (rows+1)) :
    (selectRowCode entry found).cost≤3 :=by
  by_cases h : entry.val<rows <;> simp [selectRowCode,h,Comp.emit,Comp.cost,Comp.pure]

noncomputable def scanJoinRows {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (permission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (found : Fin (rows+1)) : Comp (Fin (rows+1)) :=by
  let tested:=Comp.emit .wordCmp (decide (cursor<hi))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (Fin (rows+1)) :=if h : branch.val=true then by
      have hc : cursor<hi :=of_decide_eq_true h
      let entry:=readRetainedScalar order permission ⟨cursor,by omega⟩
      let picked:=selectRowCode entry.val found
      let next:=Comp.emit .wordAdd (cursor+1)
      let tail:=scanJoinRows order permission hi hhi next.val picked.val
      exact {val:=tail.val,trace:=entry.trace++picked.trace++next.trace++[.call]++tail.trace}
    else Comp.pure found
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}
termination_by hi-cursor
decreasing_by
  simp_all only [Comp.emit_val]
  omega

theorem scanJoinRows_cost {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (permission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (found : Fin (rows+1)) :
    (scanJoinRows order permission hi hhi cursor found).cost≤11*(hi-cursor)+2 :=by
  induction hb : hi-cursor using Nat.strong_induction_on generalizing cursor found with
  | h budget ih=>
      by_cases hc : cursor<hi
      · let index : Fin n:=⟨cursor,by omega⟩
        let entry:=readRetainedScalar order permission index
        let picked:=selectRowCode entry.val found
        have ht:=ih (hi-(cursor+1)) (by omega) (cursor+1) picked.val rfl
        have he:=readRetainedScalar_cost order permission index
        have hp:=selectRowCode_cost entry.val found
        rw [scanJoinRows]
        simp only [Comp.emit_val,hc,decide_true,↓reduceDIte,Comp.cost,List.length_append,
          Comp.emit,List.length_cons,List.length_nil]
        simp only [Comp.cost] at ht he hp
        dsimp only [index,entry,picked] at ht he hp
        omega
      · rw [scanJoinRows]
        simp [hc,Comp.emit,Comp.cost,Comp.pure]

@[inline] def scatterRequest {capacity requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers) (entry : Fin (requests+rows))
    (rowCode : Fin (rows+1)) : Comp (RetainedScalarArray capacity ℕ requests) :=by
  let tested:=Comp.emit .wordCmp (decide (entry.val<rows))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (RetainedScalarArray capacity ℕ requests) :=if h : branch.val=true then
    Comp.pure pointers
    else by
      have hn : ¬entry.val<rows :=by intro hr;exact h (decide_eq_true hr)
      let request:=Comp.emit .wordSub (entry.val-rows)
      have hr : request.val<requests :=by change entry.val-rows<requests;have:=entry.isLt;omega
      let written:=writeRetainedScalar pointers permission ⟨request.val,hr⟩ rowCode.val
      exact {val:=written.val,trace:=request.trace++written.trace}
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}

theorem scatterRequest_span {capacity requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers) (entry : Fin (requests+rows))
    (rowCode : Fin (rows+1)) : (scatterRequest pointers permission entry rowCode).val.span=pointers.span :=by
  by_cases h : entry.val<rows <;> simp [scatterRequest,h,Comp.emit_val,Comp.pure_val,writeRetainedScalar_span]

theorem scatterRequest_owned {capacity requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers) (entry : Fin (requests+rows))
    (rowCode : Fin (rows+1)) : ScalarArrayOwnership live (scatterRequest pointers permission entry rowCode).val :=by
  unfold ScalarArrayOwnership
  rw [scatterRequest_span]
  exact permission

theorem scatterRequest_cost {capacity requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers) (entry : Fin (requests+rows))
    (rowCode : Fin (rows+1)) : (scatterRequest pointers permission entry rowCode).cost≤7 :=by
  by_cases h : entry.val<rows
  · simp [scatterRequest,h,Comp.emit,Comp.cost,Comp.pure]
  · have hr : entry.val-rows<requests :=by have:=entry.isLt;omega
    have hw:=writeRetainedScalar_cost pointers permission ⟨entry.val-rows,hr⟩ rowCode.val
    simp only [scatterRequest,Comp.emit_val,h,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    simp only [Comp.cost] at hw
    omega

noncomputable def scatterJoinRequests {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order)
    (hi : ℕ) (hhi : hi≤n) (cursor : ℕ) (rowCode : Fin (rows+1))
    (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers)
    (separate : ScalarSpan.Disjoint order.span pointers.span) : Comp (RetainedScalarArray capacity ℕ requests) :=by
  let tested:=Comp.emit .wordCmp (decide (cursor<hi))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (RetainedScalarArray capacity ℕ requests) :=if h : branch.val=true then by
      have hc : cursor<hi :=of_decide_eq_true h
      let entry:=readRetainedScalar order orderPermission ⟨cursor,by omega⟩
      let written:=scatterRequest pointers permission entry.val rowCode
      let next:=Comp.emit .wordAdd (cursor+1)
      let tail:=scatterJoinRequests order orderPermission hi hhi next.val rowCode written.val
        (scatterRequest_owned pointers permission entry.val rowCode)
        (by rw [scatterRequest_span];exact separate)
      exact {val:=tail.val,trace:=entry.trace++written.trace++next.trace++[.call]++tail.trace}
    else Comp.pure pointers
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}
termination_by hi-cursor
decreasing_by
  simp_all only [Comp.emit_val]
  omega

theorem scatterJoinRequests_cost {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order)
    (hi : ℕ) (hhi : hi≤n) (cursor : ℕ) (rowCode : Fin (rows+1))
    (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers)
    (separate : ScalarSpan.Disjoint order.span pointers.span) :
    (scatterJoinRequests order orderPermission hi hhi cursor rowCode pointers permission separate).cost≤15*(hi-cursor)+2 :=by
  induction hb : hi-cursor using Nat.strong_induction_on generalizing cursor pointers with
  | h budget ih=>
      by_cases hc : cursor<hi
      · let index : Fin n:=⟨cursor,by omega⟩
        let entry:=readRetainedScalar order orderPermission index
        let written:=scatterRequest pointers permission entry.val rowCode
        have hwOwned:=scatterRequest_owned pointers permission entry.val rowCode
        have hwSeparate : ScalarSpan.Disjoint order.span written.val.span :=by
          rw [scatterRequest_span]
          exact separate
        have ht:=ih (hi-(cursor+1)) (by omega) (cursor+1) written.val hwOwned hwSeparate rfl
        have he:=readRetainedScalar_cost order orderPermission index
        have hw:=scatterRequest_cost pointers permission entry.val rowCode
        rw [scatterJoinRequests]
        simp only [Comp.emit_val,hc,decide_true,↓reduceDIte,Comp.cost,List.length_append,
          Comp.emit,List.length_cons,List.length_nil]
        simp only [Comp.cost] at ht he hw
        dsimp only [index,entry,written] at ht he hw
        omega
      · rw [scatterJoinRequests]
        simp [hc,Comp.emit,Comp.cost,Comp.pure]

theorem scatterJoinRequests_span {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order)
    (hi : ℕ) (hhi : hi≤n) (cursor : ℕ) (rowCode : Fin (rows+1))
    (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers)
    (separate : ScalarSpan.Disjoint order.span pointers.span) :
    (scatterJoinRequests order orderPermission hi hhi cursor rowCode pointers permission separate).val.span=pointers.span :=by
  induction hb : hi-cursor using Nat.strong_induction_on generalizing cursor pointers with
  | h budget ih=>
      by_cases hc : cursor<hi
      · let index : Fin n:=⟨cursor,by omega⟩
        let entry:=readRetainedScalar order orderPermission index
        let written:=scatterRequest pointers permission entry.val rowCode
        have hwOwned:=scatterRequest_owned pointers permission entry.val rowCode
        have hwSeparate : ScalarSpan.Disjoint order.span written.val.span :=by
          rw [scatterRequest_span]
          exact separate
        have ht:=ih (hi-(cursor+1)) (by omega) (cursor+1) written.val hwOwned hwSeparate rfl
        rw [scatterJoinRequests]
        simp only [Comp.emit_val,hc,decide_true,↓reduceDIte]
        exact ht.trans (scatterRequest_span pointers permission entry.val rowCode)
      · rw [scatterJoinRequests]
        simp [hc,Comp.emit_val,Comp.pure_val]

theorem scatterJoinRequests_owned {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order)
    (hi : ℕ) (hhi : hi≤n) (cursor : ℕ) (rowCode : Fin (rows+1))
    (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers)
    (separate : ScalarSpan.Disjoint order.span pointers.span) :
    ScalarArrayOwnership live (scatterJoinRequests order orderPermission hi hhi cursor rowCode pointers permission separate).val :=by
  unfold ScalarArrayOwnership
  rw [scatterJoinRequests_span]
  exact permission

end SSSP.Auxiliary.StoredJoinRanges
