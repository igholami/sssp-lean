import SSSP.Primitives.SFMDescriptorMemberOrigin
import SSSP.Primitives.SFMDescriptorIntervalGeometry

/-! A covered position receives a correct physical member pointer and cache
when its descriptor is fully refreshed. Later refreshes preserve correctness.
The covering visit is a proof witness, not a search performed at runtime. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNodes_establishes_member_origin {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining ≤ state.arena.contents.table.written)
    (valid : DescriptorRangeValid state cursor remaining bounded)
    (inside : DescriptorRangeInside state clipLower clipUpper cursor remaining bounded)
    (i : Fin slots)
    (covered : ∃ j,∃ hj : cursor ≤ j,∃ hi : j < cursor+remaining,
      (state.layout.lower.view (descriptorNodeAt state j (by omega))).val ≤ i.val ∧
      i.val < (state.layout.upper.view (descriptorNodeAt state j (by omega))).val)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.refreshDescriptorNodes clipLower clipUpper cursor remaining bounded).val=some updated) :
    DescriptorContains state cursor remaining (updated.nodeOf.view i).val := by
  obtain ⟨j,hj,hi,hl,hu⟩:=covered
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
      have tailBound : cursor+1+(remaining-1) ≤ next.val.arena.contents.table.written := by rw [next.property];omega
      simp only [Comp.bindCertified_val,Comp.wordAdd_val,Comp.wordSub_val,Comp.invoke_val] at run
      by_cases current : j=cursor
      · subst j
        have geometry:=valid cursor le_rfl (by omega)
        have exposure:=inside cursor le_rfl (by omega)
        have member : (state.layout.lower.view node).val ≤ i.val ∧ i.val < (state.layout.upper.view node).val := ⟨hl,hu⟩
        have first := state.refreshDescriptorNode_exposed_pointer node clipLower clipUpper geometry.1 geometry.2
          i member exposure.1 exposure.2 next stepRun
        have tail := next.val.refreshDescriptorNodes_member_origin clipLower clipUpper (cursor+1) (remaining-1)
          tailBound i updated run
        rcases tail with unchanged|visited
        · refine ⟨cursor,le_rfl,by omega,?_⟩
          have word : descriptorNodeWord state cursor=node.val := by
            simp only [descriptorNodeWord,dif_pos readable,descriptorNodeAt,node,index]
          exact word.trans (unchanged.trans first).symm
        · have before := (frame.descriptorContains (cursor+1) (remaining-1) (updated.nodeOf.view i).val).mp visited
          obtain ⟨j,hj,hi,value⟩:=before
          exact ⟨j,by omega,by omega,value⟩
      · have tailValid : DescriptorRangeValid next.val (cursor+1) (remaining-1) tailBound := by
          apply frame.rangeValid (cursor+1) (remaining-1) (by omega) tailBound
          intro t ht htu
          exact valid t (by omega) (by omega)
        have tailInside : DescriptorRangeInside next.val clipLower clipUpper (cursor+1) (remaining-1) tailBound := by
          apply frame.rangeInside clipLower clipUpper (cursor+1) (remaining-1) (by omega) tailBound
          intro t ht htu
          exact inside t (by omega) (by omega)
        have tailCovered : ∃ t,∃ ht : cursor+1 ≤ t,∃ htu : t < cursor+1+(remaining-1),
            (next.val.layout.lower.view (descriptorNodeAt next.val t (by omega))).val ≤ i.val ∧
            i.val < (next.val.layout.upper.view (descriptorNodeAt next.val t (by omega))).val := by
          have beforeBound : cursor+1+(remaining-1) ≤ state.arena.contents.table.written := by omega
          have beforeCovers : DescriptorRangeCovers state i.val (i.val+1) (cursor+1) (remaining-1) beforeBound := by
            intro x hxl hxu
            have same : x=i := Fin.ext (by omega)
            subst x
            exact ⟨j,by omega,by omega,hl,hu⟩
          have afterCovers := frame.rangeCovers i.val (i.val+1) (cursor+1) (remaining-1)
            beforeBound tailBound beforeCovers
          exact afterCovers i le_rfl (by omega)
        have tail := refreshDescriptorNodes_establishes_member_origin next.val clipLower clipUpper (cursor+1) (remaining-1)
          tailBound tailValid tailInside i tailCovered updated run
        have before := (frame.descriptorContains (cursor+1) (remaining-1) (updated.nodeOf.view i).val).mp tail
        obtain ⟨j,hj,hi,value⟩:=before
        exact ⟨j,by omega,by omega,value⟩
termination_by remaining
decreasing_by omega

end RegisterDyadicState
end SSSP.Primitives
