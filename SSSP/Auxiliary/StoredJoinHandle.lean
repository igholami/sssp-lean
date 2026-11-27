import SSSP.Model.CostModel

/-! One-word join handles. Rows occupy the initial interval and requests the
following interval. The Sum view is a mathematical specification only; runtime
key reads branch on the actual handle word and subtract the row count only for
requests. No compound Sum-record copying or free list mapping is performed. -/
set_option autoImplicit false
namespace SSSP.Auxiliary.StoredJoinHandle
open SSSP.Model

abbrev Handle (requests rows : ℕ) :=Fin (requests+rows)

def view {requests rows : ℕ} (i : Handle requests rows) : Sum (Fin requests) (Fin rows) :=
  if h : i.val<rows then .inr ⟨i.val,h⟩ else .inl ⟨i.val-rows,by have:=i.isLt;omega⟩

def encode {requests rows : ℕ} : Sum (Fin requests) (Fin rows)→Handle requests rows
  | .inr row=>⟨row.val,by have:=row.isLt;omega⟩
  | .inl request=>⟨rows+request.val,by have:=request.isLt;omega⟩

theorem view_encode {requests rows : ℕ} (entry : Sum (Fin requests) (Fin rows)) :
    view (encode entry)=entry :=by
  cases entry with
  | inr row=>simp [view,encode,row.isLt]
  | inl request=>
      have h : ¬rows+request.val<rows :=by omega
      simp [view,encode,h,Nat.add_sub_cancel_left]

theorem encode_view {requests rows : ℕ} (i : Handle requests rows) : encode (view i)=i :=by
  unfold view
  split_ifs with h
  · rfl
  · apply Fin.ext
    change rows+(i.val-rows)=i.val
    omega

@[inline] def decode {requests rows : ℕ} (i : Handle requests rows) : Comp (Sum (Fin requests) (Fin rows)) :=by
  let tested:=Comp.emit .wordCmp (decide (i.val<rows))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (Sum (Fin requests) (Fin rows)) :=if h : branch.val=true then
    Comp.pure (.inr ⟨i.val,of_decide_eq_true h⟩)
    else by
      let offset:=Comp.emit .wordSub (i.val-rows)
      have hn : ¬i.val<rows :=by intro hp;exact h (decide_eq_true hp)
      exact {val:=.inl ⟨offset.val,by change i.val-rows<requests;have:=i.isLt;omega⟩,trace:=offset.trace}
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}

theorem decode_val {requests rows : ℕ} (i : Handle requests rows) : (decode i).val=view i :=by
  by_cases h : i.val<rows <;> simp [decode,view,h,Comp.emit_val,Comp.pure_val]

theorem decode_cost {requests rows : ℕ} (i : Handle requests rows) : (decode i).cost≤3 :=by
  by_cases h : i.val<rows <;> simp [decode,h,Comp.emit,Comp.pure,Comp.cost]

@[inline] def readKey {α : Type} {requests rows : ℕ}
    (requestRead : Fin requests→Comp α) (rowRead : Fin rows→Comp α)
    (i : Handle requests rows) : Comp α :=by
  let tested:=Comp.emit .wordCmp (decide (i.val<rows))
  let branch:=Comp.emit .branch tested.val
  let run : Comp α :=if h : branch.val=true then
      Comp.bind (Comp.emit .call ()) fun _=>rowRead ⟨i.val,of_decide_eq_true h⟩
    else by
      let offset:=Comp.emit .wordSub (i.val-rows)
      have hn : ¬i.val<rows :=by intro hp;exact h (decide_eq_true hp)
      have hi : offset.val<requests :=by change i.val-rows<requests;have:=i.isLt;omega
      let read:=requestRead ⟨offset.val,hi⟩
      exact {val:=read.val,trace:=offset.trace++[.call]++read.trace}
  exact {val:=run.val,trace:=tested.trace++branch.trace++run.trace}

theorem readKey_val {α : Type} {requests rows : ℕ}
    (requestRead : Fin requests→Comp α) (rowRead : Fin rows→Comp α) (i : Handle requests rows) :
    (readKey requestRead rowRead i).val=
      Sum.elim (fun request=>(requestRead request).val) (fun row=>(rowRead row).val) (view i) :=by
  by_cases h : i.val<rows <;> simp [readKey,view,h,Comp.bind_val',Comp.emit_val,Comp.pure_val]

theorem readKey_cost {α : Type} {requests rows : ℕ}
    (requestRead : Fin requests→Comp α) (rowRead : Fin rows→Comp α) (i : Handle requests rows)
    (cRequest cRow : ℕ) (hRequest : ∀j,(requestRead j).cost≤cRequest)
    (hRow : ∀j,(rowRead j).cost≤cRow) :
    (readKey requestRead rowRead i).cost≤max (cRequest+4) (cRow+3) :=by
  by_cases h : i.val<rows
  · have hr:=hRow ⟨i.val,h⟩
    have hm:=Nat.le_max_right (cRequest+4) (cRow+3)
    simp only [readKey,Comp.emit_val,h,decide_true,↓reduceDIte,Comp.cost,List.length_append,
      Comp.emit,Comp.bind,List.length_cons,List.length_nil,Comp.bind_cost',Comp.emit_cost] at hr ⊢
    omega
  · have hi : i.val-rows<requests :=by have:=i.isLt;omega
    have hr:=hRequest ⟨i.val-rows,hi⟩
    have hm:=Nat.le_max_left (cRequest+4) (cRow+3)
    simp only [readKey,Comp.emit_val,h,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.cost,
      List.length_append,Comp.emit,List.length_cons,List.length_nil] at hr ⊢
    omega

end SSSP.Auxiliary.StoredJoinHandle
