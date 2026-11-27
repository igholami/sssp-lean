import SSSP.Primitives.SFMDescriptorRefreshCorrectness
import SSSP.Primitives.SFMDescriptorNodeRefreshSuccess
import SSSP.Primitives.SFMDescriptorMinimumCorrectness

/-! Well-formed retained descriptor intervals make the actual refresh loop
succeed. No executable choice or reconstructed descriptor list is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

def DescriptorRangeValid {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (cursor remaining : ℕ)
    (bounded : cursor+remaining≤state.arena.contents.table.written) : Prop :=
  ∀ j (hj : cursor≤j) (hi : j<cursor+remaining),
    (state.layout.lower.view (descriptorNodeAt state j (by omega))).val<
      (state.layout.upper.view (descriptorNodeAt state j (by omega))).val ∧
    (state.layout.upper.view (descriptorNodeAt state j (by omega))).val≤slots

theorem NodeColumnsUpdate.rangeValid {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after)
    (cursor count : ℕ) (beforeBound : cursor+count≤before.arena.contents.table.written)
    (afterBound : cursor+count≤after.arena.contents.table.written)
    (valid : DescriptorRangeValid before cursor count beforeBound) :
    DescriptorRangeValid after cursor count afterBound := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  exact valid

theorem refreshDescriptorNodes_success {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining≤state.arena.contents.table.written)
    (valid : DescriptorRangeValid state cursor remaining bounded) :
    ∃ updated,(state.refreshDescriptorNodes clipLower clipUpper cursor remaining bounded).val=some updated ∧
      NodeColumnsUpdate state updated := by
  by_cases zero : remaining=0
  · subst remaining
    refine ⟨state,?_,NodeColumnsUpdate.refl state⟩
    rw [refreshDescriptorNodes]
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,decide_true,dite_true,Comp.pure_val]
  · have positive : 0<remaining := by omega
    have readable : cursor<state.arena.contents.table.written := by omega
    let node := descriptorNodeAt state cursor readable
    have geometry := valid cursor le_rfl (by omega)
    obtain ⟨next,stepRun,frame⟩ := state.refreshDescriptorNode_success node clipLower clipUpper geometry.1 geometry.2
    have tailBound : cursor+1+(remaining-1)≤next.val.arena.contents.table.written := by rw [next.property];omega
    have tailValid : DescriptorRangeValid next.val (cursor+1) (remaining-1) tailBound := by
      apply frame.rangeValid (cursor+1) (remaining-1) (by omega) tailBound
      intro j hj hu
      exact valid j (by omega) (by omega)
    obtain ⟨updated,tailRun,tailFrame⟩ := refreshDescriptorNodes_success next.val clipLower clipUpper
      (cursor+1) (remaining-1) tailBound tailValid
    refine ⟨updated,?_,frame.trans tailFrame⟩
    rw [refreshDescriptorNodes]
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,decide_eq_false zero,
      Bool.false_eq_true,dite_false,Comp.bind_val',Comp.invoke_val,Comp.branchValue_val]
    change (match (state.refreshDescriptorNode node clipLower clipUpper).val with
      | none => Comp.pure none
      | some result => (Comp.wordAdd cursor 1).bindCertified fun next hnext =>
          (Comp.wordSub remaining 1).bindCertified fun left hleft =>
            Comp.invoke fun _=>refreshDescriptorNodes result.val clipLower clipUpper next left (by
              rw [hnext,hleft,Comp.wordAdd_val,Comp.wordSub_val,result.property];omega)).val=some updated
    rw [stepRun]
    exact tailRun
termination_by remaining
decreasing_by omega

end RegisterDyadicState
end SSSP.Primitives
