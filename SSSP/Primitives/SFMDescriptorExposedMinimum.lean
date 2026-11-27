import SSSP.Primitives.SFMDescriptorWordInvariant

/-! Initializing an entirely exposed descriptor establishes every selected
node minimum by actual scans; later owner folds only read these caches. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNodes_exposed_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining ≤ state.arena.contents.table.written)
    (valid : DescriptorRangeValid state cursor remaining bounded)
    (target : ℕ) (targetLower : cursor ≤ target) (targetUpper : target < cursor+remaining)
    (exposure : clipLower ≤ (state.layout.lower.view (descriptorNodeAt state target (by omega))).val ∧
      (state.layout.upper.view (descriptorNodeAt state target (by omega))).val ≤ clipUpper)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.refreshDescriptorNodes clipLower clipUpper cursor remaining bounded).val=some updated) :
    NodeMinimumWordCorrect updated (descriptorNodeWord state target) := by
  rw [refreshDescriptorNodes] at run
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val] at run
  split_ifs at run with stop
  · have zero : remaining=0 := of_decide_eq_true stop
    omega
  · have positive : 0 < remaining := by
      have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
      omega
    have readable : cursor < state.arena.contents.table.written := by omega
    let index : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
    let node := (state.arena.contents.read index readable).val
    simp only [Comp.bind_val',Comp.invoke_val] at run
    split at run
    · simp only [Comp.pure_val,reduceCtorEq] at run
    · rename_i next equation
      have stepRun : (state.refreshDescriptorNode node clipLower clipUpper).val=some next := by
        simpa only [Comp.branchValue_val] using equation
      have frame := state.refreshDescriptorNode_update node clipLower clipUpper next stepRun
      have geometry := valid cursor le_rfl (by omega)
      simp only [Comp.bindCertified_val,Comp.wordAdd_val,Comp.wordSub_val,Comp.invoke_val] at run
      have tailBound : cursor+1+(remaining-1) ≤ next.val.arena.contents.table.written := by rw [next.property];omega
      have tailValid : DescriptorRangeValid next.val (cursor+1) (remaining-1) tailBound := by
        apply frame.rangeValid (cursor+1) (remaining-1) (by omega) tailBound
        intro j hj hu
        exact valid j (by omega) (by omega)
      by_cases current : target=cursor
      · subst target
        have firstMin : NodeMinimumWordCorrect next.val (descriptorNodeWord state cursor) := by
          simpa only [descriptorNodeWord,dif_pos readable,descriptorNodeAt,node,index] using
            state.refreshDescriptorNode_exposed_minimum node clipLower clipUpper geometry.1 geometry.2
              exposure.1 exposure.2 next stepRun
        exact next.val.refreshDescriptorNodes_preserves_minimum clipLower clipUpper (cursor+1) (remaining-1)
          tailBound (descriptorNodeWord state cursor) updated run firstMin
      · have targetBound : target+1 ≤ state.arena.contents.table.written := by omega
        have targetAfter : target+1 ≤ next.val.arena.contents.table.written := by rw [next.property];omega
        have isolated : DescriptorRangeInside state clipLower clipUpper target 1 targetBound := by
          intro j hj hu
          have same : j=target := by omega
          subst j
          exact exposure
        have afterInside:=frame.rangeInside clipLower clipUpper target 1 targetBound targetAfter isolated
        have result := refreshDescriptorNodes_exposed_minimum next.val clipLower clipUpper
          (cursor+1) (remaining-1) tailBound tailValid target (by omega) (by omega)
          (afterInside target le_rfl (by omega)) updated run
        rw [frame.descriptorNodeWord] at result
        exact result

termination_by remaining
decreasing_by omega

end RegisterDyadicState
end SSSP.Primitives
