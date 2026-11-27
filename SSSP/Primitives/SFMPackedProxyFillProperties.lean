import SSSP.Primitives.SFMPackedProxyFill

/-! The executed proxy fill preserves its allocation and writes only the
requested prefix. Its source payloads keep the lower tier's original index. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] findMinBuiltSFMPacked

theorem fillSFMPackedProxyKeys_spans {capacity sourceSlots targetSlots k : ℕ}
    {before : ScalarArena capacity} {sourceLive targetLive : List (ScalarSpan capacity)}
    {dimensions : SFMPackedDimensions sourceSlots} {parameters : SFMPackedComponentParameters}
    (source : BuiltSFMPackedForest dimensions parameters k before sourceLive)
    (target : RegisterKeyColumns capacity targetSlots k targetLive)
    (cursor sourceBase remaining width : ℕ) (targetBound : cursor+remaining ≤ targetSlots)
    (sourceBound : ∀ j : ℕ,j < remaining → sourceBase+j*width < sourceSlots) :
    let output:=(fillSFMPackedProxyKeys source target cursor sourceBase remaining width targetBound sourceBound).val
    output.finite.span=target.finite.span ∧ output.positive.span=target.positive.span ∧
      output.negative.span=target.negative.span ∧ output.index.span=target.index.span := by
  rw [fillSFMPackedProxyKeys]
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val]
  split_ifs with stop
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · have positive : 0 < remaining := by
      have nonzero : remaining≠0:=fun zero=>stop (decide_eq_true zero)
      omega
    simp only [Comp.bind_val',Comp.invoke_val,Comp.bindCertified_val,Comp.wordAdd_val,Comp.wordSub_val]
    let sourceIndex : Fin sourceSlots:=⟨sourceBase,by simpa using sourceBound 0 positive⟩
    let targetIndex : Fin targetSlots:=⟨cursor,by omega⟩
    let written:=(target.write targetIndex (findMinBuiltSFMPacked source sourceIndex).val).val
    have nextTarget : cursor+1+(remaining-1) ≤ targetSlots:=by omega
    have nextSource : ∀ j : ℕ,j < remaining-1 → sourceBase+width+j*width < sourceSlots:=by
      intro j hj
      have bound:=sourceBound (j+1) (by omega)
      convert bound using 1 <;> ring
    have frame:=fillSFMPackedProxyKeys_spans source written (cursor+1) (sourceBase+width)
      (remaining-1) width nextTarget nextSource
    dsimp only [written,sourceIndex,targetIndex] at frame
    simpa only [RegisterKeyColumns.write_finite_span,RegisterKeyColumns.write_positive_span,
      RegisterKeyColumns.write_negative_span,RegisterKeyColumns.write_index_span] using frame
termination_by remaining
decreasing_by omega

theorem fillSFMPackedProxyKeys_outside {capacity sourceSlots targetSlots k : ℕ}
    {before : ScalarArena capacity} {sourceLive targetLive : List (ScalarSpan capacity)}
    {dimensions : SFMPackedDimensions sourceSlots} {parameters : SFMPackedComponentParameters}
    (source : BuiltSFMPackedForest dimensions parameters k before sourceLive)
    (target : RegisterKeyColumns capacity targetSlots k targetLive)
    (cursor sourceBase remaining width : ℕ) (targetBound : cursor+remaining ≤ targetSlots)
    (sourceBound : ∀ j : ℕ,j < remaining → sourceBase+j*width < sourceSlots)
    (i : Fin targetSlots) (outside : i.val < cursor ∨ cursor+remaining ≤ i.val) :
    ((fillSFMPackedProxyKeys source target cursor sourceBase remaining width targetBound sourceBound).val.entry i)=target.entry i := by
  rw [fillSFMPackedProxyKeys]
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val]
  split_ifs with stop
  · rfl
  · have positive : 0 < remaining := by
      have nonzero : remaining≠0:=fun zero=>stop (decide_eq_true zero)
      omega
    simp only [Comp.bind_val',Comp.invoke_val,Comp.bindCertified_val,Comp.wordAdd_val,Comp.wordSub_val]
    let sourceIndex : Fin sourceSlots:=⟨sourceBase,by simpa using sourceBound 0 positive⟩
    let targetIndex : Fin targetSlots:=⟨cursor,by omega⟩
    let written:=(target.write targetIndex (findMinBuiltSFMPacked source sourceIndex).val).val
    have nextTarget : cursor+1+(remaining-1) ≤ targetSlots:=by omega
    have nextSource : ∀ j : ℕ,j < remaining-1 → sourceBase+width+j*width < sourceSlots:=by
      intro j hj
      have bound:=sourceBound (j+1) (by omega)
      convert bound using 1 <;> ring
    have nextOutside : i.val < cursor+1 ∨ cursor+1+(remaining-1) ≤ i.val:=by omega
    have unchanged:=fillSFMPackedProxyKeys_outside source written (cursor+1) (sourceBase+width)
      (remaining-1) width nextTarget nextSource i nextOutside
    have different : targetIndex≠i:=by intro same;have value:=congrArg Fin.val same;dsimp only [targetIndex] at value;omega
    have stored:=RegisterKeyColumns.write_other target targetIndex i
      (findMinBuiltSFMPacked source sourceIndex).val different
    exact unchanged.trans stored
termination_by remaining
decreasing_by omega

theorem fillSFMPackedProxyKeys_inside {capacity sourceSlots targetSlots k : ℕ}
    {before : ScalarArena capacity} {sourceLive targetLive : List (ScalarSpan capacity)}
    {dimensions : SFMPackedDimensions sourceSlots} {parameters : SFMPackedComponentParameters}
    (source : BuiltSFMPackedForest dimensions parameters k before sourceLive)
    (target : RegisterKeyColumns capacity targetSlots k targetLive)
    (cursor sourceBase remaining width : ℕ) (targetBound : cursor+remaining ≤ targetSlots)
    (sourceBound : ∀ j : ℕ,j < remaining → sourceBase+j*width < sourceSlots)
    (i : Fin targetSlots) (lower : cursor ≤ i.val) (upper : i.val < cursor+remaining) :
    ((fillSFMPackedProxyKeys source target cursor sourceBase remaining width targetBound sourceBound).val.entry i)=
      (findMinBuiltSFMPacked source ⟨sourceBase+(i.val-cursor)*width,sourceBound _ (by omega)⟩).val := by
  rw [fillSFMPackedProxyKeys]
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val]
  split_ifs with stop
  · have empty : remaining=0:=of_decide_eq_true stop
    omega
  · have positive : 0 < remaining := by
      have nonzero : remaining≠0:=fun zero=>stop (decide_eq_true zero)
      omega
    simp only [Comp.bind_val',Comp.invoke_val,Comp.bindCertified_val,Comp.wordAdd_val,Comp.wordSub_val]
    let sourceIndex : Fin sourceSlots:=⟨sourceBase,by simpa using sourceBound 0 positive⟩
    let targetIndex : Fin targetSlots:=⟨cursor,by omega⟩
    let written:=(target.write targetIndex (findMinBuiltSFMPacked source sourceIndex).val).val
    have nextTarget : cursor+1+(remaining-1) ≤ targetSlots:=by omega
    have nextSource : ∀ j : ℕ,j < remaining-1 → sourceBase+width+j*width < sourceSlots:=by
      intro j hj
      have bound:=sourceBound (j+1) (by omega)
      convert bound using 1 <;> ring
    change ((fillSFMPackedProxyKeys source written (cursor+1) (sourceBase+width)
      (remaining-1) width nextTarget nextSource).val.entry i)=_
    by_cases current : i.val=cursor
    · have unchanged:=fillSFMPackedProxyKeys_outside source written (cursor+1) (sourceBase+width)
        (remaining-1) width nextTarget nextSource i (Or.inl (by omega))
      rw [unchanged]
      have same : i=targetIndex:=Fin.ext current
      refine (congrArg (fun index : Fin targetSlots=>written.entry index) same).trans ?_
      refine (RegisterKeyColumns.write_same target targetIndex
        (findMinBuiltSFMPacked source sourceIndex).val).trans ?_
      apply congrArg (fun index : Fin sourceSlots=>(findMinBuiltSFMPacked source index).val)
      apply Fin.ext
      simp only [sourceIndex,Fin.val_mk,current,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    · have nextLower : cursor+1 ≤ i.val:=by omega
      have nextUpper : i.val < cursor+1+(remaining-1):=by omega
      have recursive:=fillSFMPackedProxyKeys_inside source written (cursor+1) (sourceBase+width)
        (remaining-1) width nextTarget nextSource i nextLower nextUpper
      refine recursive.trans ?_
      apply congrArg (fun index : Fin sourceSlots=>(findMinBuiltSFMPacked source index).val)
      apply Fin.ext
      have difference : i.val-cursor=(i.val-(cursor+1))+1:=by omega
      simp only [Fin.val_mk]
      rw [difference,Nat.add_mul,Nat.one_mul]
      omega
termination_by remaining
decreasing_by omega

end SSSP.Primitives
