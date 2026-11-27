import SSSP.Auxiliary.StoredJoinRanges

/-! Logical views and proofs for the actual retained range kernels.
The views below occur only in specifications; the kernels read their arrays
through the counted, ownership-checked access blocks. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary.StoredJoinRanges
open SSSP.Model SSSP.Primitives
open scoped Classical

def handleView {capacity n p : ℕ} (order : RetainedScalarArray capacity (Fin p) n) (i : Fin n) : Fin p :=
  order.cells[i.val]'(by rw [order.size_eq];exact i.isLt)

def pointerView {capacity requests : ℕ} (pointers : RetainedScalarArray capacity ℕ requests)
    (i : Fin requests) : ℕ :=pointers.cells[i.val]'(by rw [pointers.size_eq];exact i.isLt)

theorem scanJoinRows_step {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (permission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (found : Fin (rows+1)) (hc : cursor<hi) :
    (scanJoinRows order permission hi hhi cursor found).val=
      (scanJoinRows order permission hi hhi (cursor+1)
        (selectRowCode (handleView order ⟨cursor,by omega⟩) found).val).val :=by
  rw [scanJoinRows]
  simp only [Comp.emit_val,hc,decide_true,↓reduceDIte,readRetainedScalar_val]
  rfl

theorem selectRowCode_positive {requests rows : ℕ} (entry : Fin (requests+rows)) (found : Fin (rows+1))
    (positive : 0<found.val) : 0<(selectRowCode entry found).val.val :=by
  rw [selectRowCode_val]
  split_ifs <;> simp_all

theorem scanJoinRows_positive {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (permission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (found : Fin (rows+1)) :
    0<found.val→0<(scanJoinRows order permission hi hhi cursor found).val.val :=by
  induction hb : hi-cursor using Nat.strong_induction_on generalizing cursor found with
  | h budget ih=>
      intro positive
      by_cases hc : cursor<hi
      · rw [scanJoinRows_step order permission hi hhi cursor found hc]
        exact ih (hi-(cursor+1)) (by omega) (cursor+1) _ rfl (selectRowCode_positive _ _ positive)
      · rw [scanJoinRows]
        simpa only [Comp.emit_val,hc,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val] using positive

theorem scanJoinRows_sound {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (permission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (found : Fin (rows+1)) :
    (scanJoinRows order permission hi hhi cursor found).val=found ∨
      ∃j : Fin n,cursor≤j.val ∧j.val<hi ∧(handleView order j).val<rows ∧
        (scanJoinRows order permission hi hhi cursor found).val.val=(handleView order j).val+1 :=by
  induction hb : hi-cursor using Nat.strong_induction_on generalizing cursor found with
  | h budget ih=>
      by_cases hc : cursor<hi
      · let index : Fin n:=⟨cursor,by omega⟩
        let picked:=selectRowCode (handleView order index) found
        rw [scanJoinRows_step order permission hi hhi cursor found hc]
        have ht:=ih (hi-(cursor+1)) (by omega) (cursor+1) picked.val rfl
        rcases ht with he|⟨j,hj,hhi',hrow,hcode⟩
        · by_cases hrow : (handleView order index).val<rows
          · right
            refine ⟨index,le_rfl,hc,hrow,?_⟩
            have hp : picked.val.val=(handleView order index).val+1 :=by simp only [picked,selectRowCode_val,hrow,↓reduceDIte]
            exact (congrArg Fin.val he).trans hp
          · left
            have hp : picked.val=found :=by simp only [picked,selectRowCode_val,hrow,↓reduceDIte]
            exact he.trans hp
        · right
          exact ⟨j,by omega,hhi',hrow,hcode⟩
      · left
        rw [scanJoinRows]
        simp only [Comp.emit_val,hc,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val]

theorem scanJoinRows_present {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (permission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (found : Fin (rows+1)) :
    (∃j : Fin n,cursor≤j.val ∧j.val<hi ∧(handleView order j).val<rows)→
      0<(scanJoinRows order permission hi hhi cursor found).val.val :=by
  induction hb : hi-cursor using Nat.strong_induction_on generalizing cursor found with
  | h budget ih=>
      rintro ⟨j,hj,hjhi,hrow⟩
      have hc : cursor<hi :=by omega
      rw [scanJoinRows_step order permission hi hhi cursor found hc]
      let index : Fin n:=⟨cursor,by omega⟩
      let picked:=selectRowCode (handleView order index) found
      by_cases he : j.val=cursor
      · have heq : j=index :=Fin.ext he
        have hcurrent : (handleView order index).val<rows :=by simpa only [heq] using hrow
        have hp : 0<picked.val.val :=by simp only [picked,selectRowCode_val,hcurrent,↓reduceDIte];omega
        exact scanJoinRows_positive order permission hi hhi (cursor+1) picked.val hp
      · apply ih (hi-(cursor+1)) (by omega) (cursor+1) picked.val rfl
        exact ⟨j,by omega,hjhi,hrow⟩

def rangeContainsRequest {capacity n requests rows : ℕ}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (cursor hi : ℕ) (request : Fin requests) : Prop :=
  ∃j : Fin n,cursor≤j.val ∧j.val<hi ∧(handleView order j).val=rows+request.val

theorem rangeContainsRequest_succ {capacity n requests rows : ℕ}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (cursor hi : ℕ) (hhi : hi≤n) (hc : cursor<hi) (request : Fin requests) :
    rangeContainsRequest order cursor hi request ↔
      (handleView order ⟨cursor,by omega⟩).val=rows+request.val ∨
        rangeContainsRequest order (cursor+1) hi request :=by
  constructor
  · rintro ⟨j,hj,hjhi,hkey⟩
    by_cases he : j.val=cursor
    · left
      have hj' : j=(⟨cursor,by omega⟩ : Fin n) :=Fin.ext he
      simpa only [hj'] using hkey
    · right
      exact ⟨j,by omega,hjhi,hkey⟩
  · rintro (hkey|⟨j,hj,hjhi,hkey⟩)
    · exact ⟨⟨cursor,by omega⟩,le_rfl,hc,hkey⟩
    · exact ⟨j,by omega,hjhi,hkey⟩

theorem rangeContainsRequest_empty {capacity n requests rows : ℕ}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (cursor hi : ℕ) (hc : hi≤cursor) (request : Fin requests) :
    ¬rangeContainsRequest order cursor hi request :=by
  rintro ⟨j,hj,hjhi,_⟩
  omega

theorem scatterRequest_pointer {capacity requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (pointers : RetainedScalarArray capacity ℕ requests) (permission : ScalarArrayOwnership live pointers)
    (entry : Fin (requests+rows)) (rowCode : Fin (rows+1)) (request : Fin requests) :
    pointerView (scatterRequest pointers permission entry rowCode).val request=
      if entry.val=rows+request.val then rowCode.val else pointerView pointers request :=by
  by_cases hrow : entry.val<rows
  · have hne : entry.val≠rows+request.val :=by omega
    simp only [pointerView,scatterRequest,Comp.emit_val,hrow,decide_true,↓reduceDIte,
      Comp.pure_val,hne,↓reduceIte]
  · have hr : entry.val-rows<requests :=by have:=entry.isLt;omega
    have hw:=writeRetainedScalar_at pointers permission ⟨entry.val-rows,hr⟩ request rowCode.val
    have heq : ((⟨entry.val-rows,hr⟩ : Fin requests)=request) ↔entry.val=rows+request.val :=by
      simp only [Fin.ext_iff]
      omega
    unfold pointerView
    simpa only [scatterRequest,Comp.emit_val,hrow,decide_false,Bool.false_eq_true,↓reduceDIte,heq] using hw

theorem scatterJoinRequests_step {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (rowCode : Fin (rows+1)) (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers) (separate : ScalarSpan.Disjoint order.span pointers.span)
    (hc : cursor<hi) :
    (scatterJoinRequests order orderPermission hi hhi cursor rowCode pointers permission separate).val=
      (scatterJoinRequests order orderPermission hi hhi (cursor+1) rowCode
        (scatterRequest pointers permission (handleView order ⟨cursor,by omega⟩) rowCode).val
        (scatterRequest_owned pointers permission _ rowCode)
        (by rw [scatterRequest_span];exact separate)).val :=by
  rw [scatterJoinRequests]
  simp only [Comp.emit_val,hc,decide_true,↓reduceDIte,readRetainedScalar_val]
  rfl

theorem scatterJoinRequests_pointer {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (rowCode : Fin (rows+1)) (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers) (separate : ScalarSpan.Disjoint order.span pointers.span)
    (request : Fin requests) :
    pointerView (scatterJoinRequests order orderPermission hi hhi cursor rowCode pointers permission separate).val request=
      if rangeContainsRequest order cursor hi request then rowCode.val else pointerView pointers request :=by
  induction hb : hi-cursor using Nat.strong_induction_on generalizing cursor pointers with
  | h budget ih=>
      by_cases hc : cursor<hi
      · let index : Fin n:=⟨cursor,by omega⟩
        let entry:=handleView order index
        let written:=scatterRequest pointers permission entry rowCode
        have hwOwned:=scatterRequest_owned pointers permission entry rowCode
        have hwSeparate : ScalarSpan.Disjoint order.span written.val.span :=by
          rw [scatterRequest_span]
          exact separate
        have ht:=ih (hi-(cursor+1)) (by omega) (cursor+1) written.val hwOwned hwSeparate rfl
        rw [scatterJoinRequests_step order orderPermission hi hhi cursor rowCode pointers permission separate hc]
        rw [ht,scatterRequest_pointer,rangeContainsRequest_succ order cursor hi hhi hc request]
        by_cases htail : rangeContainsRequest order (cursor+1) hi request
        · simp only [htail,or_true,↓reduceIte]
        · by_cases hcurrent : entry.val=rows+request.val
          · dsimp only [entry,index] at hcurrent
            simp only [htail,entry,index,hcurrent,or_false,↓reduceIte]
          · dsimp only [entry,index] at hcurrent
            simp only [htail,entry,index,hcurrent,or_false,↓reduceIte]
      · have hnone:=rangeContainsRequest_empty order cursor hi (by omega) request
        rw [scatterJoinRequests]
        simp only [Comp.emit_val,hc,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val,hnone,↓reduceIte]

theorem scatterJoinRequests_word_bound {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (orderPermission : ScalarArrayOwnership live order) (hi : ℕ) (hhi : hi≤n)
    (cursor : ℕ) (rowCode : Fin (rows+1)) (pointers : RetainedScalarArray capacity ℕ requests)
    (permission : ScalarArrayOwnership live pointers) (separate : ScalarSpan.Disjoint order.span pointers.span)
    (bounded : ∀i,pointerView pointers i≤rows) (request : Fin requests) :
    pointerView (scatterJoinRequests order orderPermission hi hhi cursor rowCode pointers permission separate).val request≤rows :=by
  rw [scatterJoinRequests_pointer]
  split_ifs
  · have:=rowCode.isLt
    omega
  · exact bounded request

end SSSP.Auxiliary.StoredJoinRanges
