import SSSP.Primitives.SFMDescriptorMinimumCorrectness
import SSSP.Primitives.SFMDescriptorCacheCorrectness

/-! The physical descriptor finish operation installs exactly the attained
minimum of the covered key interval. This combines the actual prefix fold
with the actual four-key-column/high-word stores. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem descriptorFinish_le {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) :
    (state.arena.finish.view id).val ≤ state.arena.contents.table.written :=
  (state.arena.interval id.val id.isLt).2


theorem finishDescriptor_interval_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (lower upper : ℕ)
    (nonempty : (state.arena.begin.view id).val < (state.arena.finish.view id).val)
    (correct : ∀ j (hj : (state.arena.begin.view id).val ≤ j) (hi : j < (state.arena.finish.view id).val),
      NodeMinimumCorrect state (descriptorNodeAt state j (by have h:=state.descriptorFinish_le id;omega)))
    (inside : ∀ j (hj : (state.arena.begin.view id).val ≤ j) (hi : j < (state.arena.finish.view id).val),
      lower ≤ (state.layout.lower.view (descriptorNodeAt state j (by have h:=state.descriptorFinish_le id;omega))).val ∧
      (state.layout.upper.view (descriptorNodeAt state j (by have h:=state.descriptorFinish_le id;omega))).val ≤ upper)
    (covers : ∀ i : Fin slots,lower ≤ i.val → i.val < upper →
      ∃ j,∃ hj : (state.arena.begin.view id).val ≤ j,∃ hi : j < (state.arena.finish.view id).val,
        (state.layout.lower.view (descriptorNodeAt state j (by have h:=state.descriptorFinish_le id;omega))).val ≤ i.val ∧
        i.val < (state.layout.upper.view (descriptorNodeAt state j (by have h:=state.descriptorFinish_le id;omega))).val) :
    ∃ finished,(state.finishDescriptor id high).val=some finished ∧
      (finished.descriptorHigh.view id)=high ∧
      (∃ i : Fin slots,lower ≤ i.val ∧ i.val < upper ∧
        (finished.descriptorMinimum.entry id).denote=(state.keys.entry i).denote) ∧
      (∀ i : Fin slots,lower ≤ i.val → i.val < upper →
        (finished.descriptorMinimum.entry id).denote ≤ (state.keys.entry i).denote) := by
  let start := (state.arena.begin.view id).val
  let finish := (state.arena.finish.view id).val
  let count := finish-start
  have ordered := state.arena.interval id.val id.isLt
  change start ≤ finish ∧ finish ≤ state.arena.contents.table.written at ordered
  have bounded : start+count ≤ state.arena.contents.table.written := by dsimp only [count];omega
  have countPositive : 0 < count := by change start < finish at nonempty;dsimp only [count];omega
  obtain ⟨best,bestRun,attained,minimum⟩ := state.foldDescriptorNodes_interval_minimum id start count lower upper
    countPositive bounded (by intro j hj hi;apply correct j hj;change j < finish;dsimp only [count] at hi;omega)
    (by intro j hj hi;apply inside j hj;change j < finish;dsimp only [count] at hi;omega)
    (by intro i hil hiu;obtain ⟨j,hj,hi,hl,hu⟩:=covers i hil hiu;exact ⟨j,hj,by change j < start+count;change j < finish at hi;dsimp only [count];omega,hl,hu⟩)
  let folded := (state.foldDescriptorNodes id start count none bounded).val
  let finished := (folded.1.storeDescriptorCache id high best).val
  have cache : finished.descriptorMinimum.entry id=best := folded.1.storeDescriptorCache_minimum id high best
  refine ⟨finished,?_,folded.1.storeDescriptorCache_high id high best,?_,?_⟩
  · simp only [finishDescriptor,Comp.bindCertified_val,Comp.invoke_val,SFMHandleColumn.read_val,
      Comp.wordSub_val,Comp.bind_val',Comp.branchValue_val]
    change (match folded.2 with
      | none=>Comp.pure none
      | some best=>Comp.bind (folded.1.storeDescriptorCache id high best)
          (fun installed=>Comp.pure (some installed))).val=some finished
    rw [bestRun]
    rfl
  · rw [cache]
    exact attained
  · rw [cache]
    exact minimum

end RegisterDyadicState
end SSSP.Primitives
