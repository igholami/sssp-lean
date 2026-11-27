import SSSP.Primitives.SFMComponentCorrectness
import SSSP.Primitives.SFMDescriptorCacheCorrectness

/-! A descriptor finish changes owners only for handles actually read from
its stream, and changes the component cache only at its supplied owner row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem finishDescriptor_owner_outside {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (i : Fin slots) (finished : RegisterDyadicState capacity slots k live)
    (run : (state.finishDescriptor id high).val=some finished)
    (absent : ¬DescriptorContains state (state.arena.begin.view id).val
      ((state.arena.finish.view id).val-(state.arena.begin.view id).val) (state.nodeOf.view i).val) :
    (finished.descId i).val=(state.descId i).val := by
  let start:=(state.arena.begin.view id).val
  let width:=(state.arena.finish.view id).val-start
  have bounded : start+width≤ state.arena.contents.table.written := by
    have h:=state.arena.interval id.val id.isLt
    change (state.arena.begin.view id).val≤ (state.arena.finish.view id).val ∧
      (state.arena.finish.view id).val≤ state.arena.contents.table.written at h
    dsimp only [start,width]
    omega
  let folded:=(state.foldDescriptorNodes id start width none bounded).val
  have frame:=state.foldDescriptorNodes_ownerOnly id start width none bounded
  have assigned:=state.foldDescriptorNodes_ownerWord id start width none bounded (state.nodeOf.view i).val
  rw [if_neg absent] at assigned
  have value : (folded.1.descId i).val=(state.descId i).val := by
    apply Fin.ext
    rw [frame.descId_ownerWord]
    simpa only [ownerWord,dif_pos (state.nodeOf.view i).isLt,descId_val] using assigned
  simp only [finishDescriptor,Comp.bindCertified_val,Comp.invoke_val,SFMHandleColumn.read_val,
    Comp.wordSub_val,Comp.bind_val',Comp.branchValue_val] at run
  change (match folded.2 with
    | none=>Comp.pure none
    | some best=>Comp.bind (folded.1.storeDescriptorCache id high best)
      (fun installed=>Comp.pure (some installed))).val=some finished at run
  cases found : folded.2 with
  | none=>simp only [found,Comp.pure_val,reduceCtorEq] at run
  | some best=>
    simp only [found,Comp.bind_val',Comp.pure_val] at run
    rw [←Option.some.inj run,storeDescriptorCache_descId]
    exact value

theorem finishDescriptor_preserves_component {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id old : Fin slots)
    (high oldHigh : Fin (slots+1)) (different : id≠old)
    (correct : ComponentCorrect state old oldHigh)
    (finished : RegisterDyadicState capacity slots k live)
    (run : (state.finishDescriptor id high).val=some finished)
    (absent : ∀i : Fin slots,old.val≤ i.val→ i.val<oldHigh.val→
      ¬DescriptorContains state (state.arena.begin.view id).val
        ((state.arena.finish.view id).val-(state.arena.begin.view id).val) (state.nodeOf.view i).val) :
    ComponentCorrect finished old oldHigh := by
  have frame:=state.finishDescriptor_frame id high finished run
  have highEq : finished.descriptorHigh.view old=state.descriptorHigh.view old := by
    rcases frame with ⟨owned,owners,best,rfl⟩
    rcases owners with ⟨column,span,rfl⟩
    exact storeDescriptorCache_other_high _ id old high best different
  have minEq : finished.descriptorMinimum.entry old=state.descriptorMinimum.entry old := by
    rcases frame with ⟨owned,owners,best,rfl⟩
    rcases owners with ⟨column,span,rfl⟩
    exact storeDescriptorCache_other_minimum _ id old high best different
  have keys:=frame.keys_eq
  refine ⟨highEq.trans correct.high_eq,?_,?_,?_,?_⟩
  · intro i lower upper
    exact frame.member_correct i (correct.member i lower upper)
  · intro i lower upper
    exact (state.finishDescriptor_owner_outside id high i finished run (absent i lower upper)).trans
      (correct.owner i lower upper)
  · obtain ⟨i,lower,upper,attained⟩:=correct.attained
    exact ⟨i,lower,upper,by rw [minEq,keys];exact attained⟩
  · intro i lower upper
    rw [minEq,keys]
    exact correct.minimum i lower upper

end RegisterDyadicState
end SSSP.Primitives
