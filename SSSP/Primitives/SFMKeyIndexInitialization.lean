import SSSP.Primitives.RegisterDyadicOperations

/-! Original SFM keys carry their actual ordered position, including infinite
keys. A counted index loop writes these words; no identity callback is stored
as a replacement for the index column. Proxy tiers instead copy the original
leaf index returned by their lower-tier minima.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def fillSFMIdentityHandles {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity slots k live) (cursor remaining : ℕ)
    (bounded : cursor+remaining≤slots) (embedding : slots≤k) :
    Comp (SFMHandleColumn capacity slots k live) :=
  (Comp.wordZeroGuard remaining).bindCertified fun guard hguard =>
    if stop : guard.val=true then Comp.pure column else
      have positive : 0<remaining := by
        have hn : remaining≠0 := by
          intro hz
          exact stop (by rw [hguard];simp only [Comp.wordZeroGuard_val,hz,decide_true])
        omega
      let i : Fin slots := ⟨cursor,by omega⟩
      let value : Fin k := ⟨cursor,by omega⟩
      Comp.bind (Comp.invoke fun _=>column.write i value) fun written =>
      (Comp.wordAdd cursor 1).bindCertified fun next hnext =>
      (Comp.wordSub remaining 1).bindCertified fun left hleft =>
        Comp.invoke fun _=>fillSFMIdentityHandles written next left
          (by rw [hnext,hleft,Comp.wordAdd_val,Comp.wordSub_val];omega) embedding
termination_by remaining
decreasing_by rw [hleft,Comp.wordSub_val];omega

theorem fillSFMIdentityHandles_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity slots k live) (cursor remaining : ℕ)
    (bounded : cursor+remaining≤slots) (embedding : slots≤k) :
    (fillSFMIdentityHandles column cursor remaining bounded embedding).cost=10*remaining+2 := by
  rw [fillSFMIdentityHandles]
  simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_cost]
  split_ifs with stop
  · have hz : remaining=0 := of_decide_eq_true stop
    simp only [Comp.pure_cost,hz]
  · have positive : 0<remaining := by
      have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
      omega
    simp only [Comp.bind_cost',Comp.invoke_cost,SFMHandleColumn.write_cost,
      Comp.bindCertified_cost,Comp.wordAdd_cost,Comp.wordSub_cost]
    rw [fillSFMIdentityHandles_cost]
    simp only [Comp.wordSub_val]
    omega
termination_by remaining
decreasing_by simp only [Comp.wordSub_val];omega

theorem fillSFMIdentityHandles_span {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity slots k live) (cursor remaining : ℕ)
    (bounded : cursor+remaining≤slots) (embedding : slots≤k) :
    (fillSFMIdentityHandles column cursor remaining bounded embedding).val.table.span=column.table.span := by
  rw [fillSFMIdentityHandles]
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val]
  split_ifs with stop
  · rfl
  · simp only [Comp.bind_val',Comp.bindCertified_val,Comp.invoke_val]
    rw [fillSFMIdentityHandles_span,SFMHandleColumn.write_span]
termination_by remaining
decreasing_by
  simp only [Comp.wordSub_val]
  have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
  omega

theorem fillSFMIdentityHandles_view {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity slots k live) (cursor remaining : ℕ)
    (bounded : cursor+remaining≤slots) (embedding : slots≤k) (j : Fin slots) :
    (fillSFMIdentityHandles column cursor remaining bounded embedding).val.view j =
      if cursor≤j.val ∧ j.val<cursor+remaining then ⟨j.val,by omega⟩ else column.view j := by
  induction remaining generalizing column cursor with
  | zero =>
    rw [fillSFMIdentityHandles]
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,decide_true,dite_true,Comp.pure_val]
    split_ifs <;> first | rfl | omega
  | succ remaining ih =>
    rw [fillSFMIdentityHandles]
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,Nat.succ_ne_zero,
      decide_false,Bool.false_eq_true,dite_false]
    let i : Fin slots := ⟨cursor,by omega⟩
    let value : Fin k := ⟨cursor,by omega⟩
    have nextBound : cursor+1+remaining≤slots := by omega
    change (fillSFMIdentityHandles (column.write i value).val (cursor+1) remaining nextBound embedding).val.view j = _
    rw [ih]
    by_cases same : i=j
    · subst j
      rw [SFMHandleColumn.write_same]
      simp only [i,Fin.val_mk]
      split_ifs <;> first | rfl | omega
    · rw [SFMHandleColumn.write_other column i j value same]
      split_ifs <;> first | rfl | have hn : cursor≠j.val := fun he=>same (Fin.ext he);omega

namespace RegisterKeyColumns

@[inline] def indexHandle {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) : SFMHandleColumn capacity slots k live :=
  ⟨columns.index,columns.index_owned,columns.index_bound⟩

@[inline] noncomputable def initializePositionIndices {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (embedding : slots≤k) :
    Comp (RegisterKeyColumns capacity slots k live) := by
  let written := Comp.invoke fun _=>fillSFMIdentityHandles columns.indexHandle 0 slots (by omega) embedding
  have span : written.val.table.span=columns.index.span := fillSFMIdentityHandles_span _ _ _ _ _
  exact {
    val := { columns with index := written.val.table
                          index_owned := written.val.owned
                          index_bound := written.val.valid
                          disjoint := by simpa only [span] using columns.disjoint }
    trace := written.trace }

theorem initializePositionIndices_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (embedding : slots≤k) :
    (columns.initializePositionIndices embedding).cost=10*slots+3 := by
  change (Comp.invoke fun _=>fillSFMIdentityHandles columns.indexHandle 0 slots (by omega) embedding).cost=_
  rw [Comp.invoke_cost,fillSFMIdentityHandles_cost]
  omega

/-- Original-key positions are present in the returned physical index column. -/
theorem initializePositionIndices_idx {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (embedding : slots≤k) (i : Fin slots) :
    ((columns.initializePositionIndices embedding).val.entry i).idx.val=i.val := by
  change ((fillSFMIdentityHandles columns.indexHandle 0 slots (by omega) embedding).val.view i).val=i.val
  rw [fillSFMIdentityHandles_view]
  simp only [Nat.zero_le,Nat.zero_add,i.isLt,and_self,ite_true]

/-- Index initialization preserves the signed payload cells themselves. -/
theorem initializePositionIndices_value {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (embedding : slots≤k) (i : Fin slots) :
    ((columns.initializePositionIndices embedding).val.entry i).value=(columns.entry i).value := rfl

end RegisterKeyColumns
end SSSP.Primitives
