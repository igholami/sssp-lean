import SSSP.Primitives.BuiltSFMPackedOperations

/-! Populate a proxy tier from the actual minima loaded from its lower tier.
Proxy payloads keep original leaf indices, including when every key is
infinite. No mathematical block-minimum callback or signed decode is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def fillSFMPackedProxyKeys {capacity sourceSlots targetSlots k : ℕ}
    {before : ScalarArena capacity} {sourceLive targetLive : List (ScalarSpan capacity)}
    {dimensions : SFMPackedDimensions sourceSlots} {parameters : SFMPackedComponentParameters}
    (source : BuiltSFMPackedForest dimensions parameters k before sourceLive)
    (target : RegisterKeyColumns capacity targetSlots k targetLive)
    (cursor sourceBase remaining width : ℕ) (targetBound : cursor+remaining≤ targetSlots)
    (sourceBound : ∀ j : ℕ,j< remaining→ sourceBase+j*width< sourceSlots) :
    Comp (RegisterKeyColumns capacity targetSlots k targetLive) :=
  (Comp.wordZeroGuard remaining).bindCertified fun guard hguard=>
    if stop : guard.val=true then Comp.pure target else
      have positive : 0< remaining := by
        have nonzero : remaining≠0 := by
          intro zero
          exact stop (by rw [hguard];simp only [Comp.wordZeroGuard_val,zero,decide_true])
        omega
      let sourceIndex : Fin sourceSlots:=⟨sourceBase,by simpa using sourceBound 0 positive⟩
      let targetIndex : Fin targetSlots:=⟨cursor,by omega⟩
      Comp.bind (findMinBuiltSFMPacked source sourceIndex) fun entry=>
      Comp.bind (Comp.invoke fun _=>target.write targetIndex entry) fun written=>
      (Comp.wordAdd cursor 1).bindCertified fun next hnext=>
      (Comp.wordAdd sourceBase width).bindCertified fun nextBase hbase=>
      (Comp.wordSub remaining 1).bindCertified fun left hleft=>
      Comp.invoke fun _=>fillSFMPackedProxyKeys source written next nextBase left width
        (by rw [hnext,hleft,Comp.wordAdd_val,Comp.wordSub_val];omega)
        (by
          intro j hj
          have bound:=sourceBound (j+1) (by rw [hleft,Comp.wordSub_val] at hj;omega)
          rw [hbase,Comp.wordAdd_val]
          convert bound using 1 <;> ring)
termination_by remaining
decreasing_by rw [hleft,Comp.wordSub_val];omega

theorem fillSFMPackedProxyKeys_cost {capacity sourceSlots targetSlots k : ℕ}
    {before : ScalarArena capacity} {sourceLive targetLive : List (ScalarSpan capacity)}
    {dimensions : SFMPackedDimensions sourceSlots} {parameters : SFMPackedComponentParameters}
    (source : BuiltSFMPackedForest dimensions parameters k before sourceLive)
    (target : RegisterKeyColumns capacity targetSlots k targetLive)
    (cursor sourceBase remaining width : ℕ) (targetBound : cursor+remaining≤ targetSlots)
    (sourceBound : ∀ j : ℕ,j< remaining→ sourceBase+j*width< sourceSlots) :
    (fillSFMPackedProxyKeys source target cursor sourceBase remaining width targetBound sourceBound).cost≤62*remaining+2 := by
  rw [fillSFMPackedProxyKeys]
  simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_cost]
  split_ifs with stop
  · have zero : remaining=0:=of_decide_eq_true stop
    simp only [Comp.pure_cost,zero]
    omega
  · have positive : 0< remaining := by
      have nonzero : remaining≠0 := by intro zero;exact stop (decide_eq_true zero)
      omega
    simp only [Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,Comp.bindCertified_cost,
      Comp.wordAdd_cost,Comp.wordSub_cost,Comp.wordAdd_val,Comp.wordSub_val]
    have query:=findMinBuiltSFMPacked_cost source ⟨sourceBase,by simpa using sourceBound 0 positive⟩
    have store:=RegisterKeyColumns.write_cost target ⟨cursor,by omega⟩
      (findMinBuiltSFMPacked source ⟨sourceBase,by simpa using sourceBound 0 positive⟩).val
    let sourceIndex : Fin sourceSlots:=⟨sourceBase,by simpa using sourceBound 0 positive⟩
    let targetIndex : Fin targetSlots:=⟨cursor,by omega⟩
    let written:=(target.write targetIndex (findMinBuiltSFMPacked source sourceIndex).val).val
    have nextTarget : cursor+1+(remaining-1)≤ targetSlots := by omega
    have nextSource : ∀ j : ℕ,j< remaining-1→ sourceBase+width+j*width< sourceSlots := by
      intro j hj
      have bound:=sourceBound (j+1) (by omega)
      convert bound using 1 <;> ring
    have recursive:=fillSFMPackedProxyKeys_cost source written (cursor+1) (sourceBase+width)
      (remaining-1) width nextTarget nextSource
    dsimp only [written,sourceIndex,targetIndex] at recursive
    omega
termination_by remaining
decreasing_by omega

end SSSP.Primitives
