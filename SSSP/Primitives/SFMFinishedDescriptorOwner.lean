import SSSP.Primitives.SFMDescriptorOwnerInvariant
import SSSP.Primitives.SFMDescriptorFinishFrame

/-! Actual descriptor finishing installs the logical component owner for
positions whose physical member handle belongs to the visited stream. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem OwnerOnlyUpdate.descId_ownerWord {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : OwnerOnlyUpdate before after)
    (i : Fin slots) : (after.descId i).val.val=ownerWord after (before.nodeOf.view i).val := by
  rcases frame with ⟨owners,span,rfl⟩
  simp only [descId_val,ownerWord,withNodeOwners,dif_pos (before.nodeOf.view i).isLt]

theorem storeDescriptorCache_descId {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (best : RegisterKeyEntry k) (i : Fin slots) :
    ((state.storeDescriptorCache id high best).val.descId i).val=(state.descId i).val := rfl

theorem finishDescriptor_owner {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (i : Fin slots) (finished : RegisterDyadicState capacity slots k live)
    (run : (state.finishDescriptor id high).val=some finished)
    (contains : DescriptorContains state (state.arena.begin.view id).val
      ((state.arena.finish.view id).val-(state.arena.begin.view id).val) (state.nodeOf.view i).val) :
    (finished.descId i).val=id := by
  let start := (state.arena.begin.view id).val
  let finish := (state.arena.finish.view id).val
  let width := finish-start
  have bounded : start+width ≤ state.arena.contents.table.written := by
    have h:=state.arena.interval id.val id.isLt
    change start ≤ finish ∧ finish ≤ state.arena.contents.table.written at h
    dsimp only [width]
    omega
  let folded := (state.foldDescriptorNodes id start width none bounded).val
  have frame := state.foldDescriptorNodes_ownerOnly id start width none bounded
  have assigned := state.foldDescriptorNodes_ownerWord id start width none bounded (state.nodeOf.view i).val
  rw [if_pos contains] at assigned
  have value : (folded.1.descId i).val=id := by
    apply Fin.ext
    rw [frame.descId_ownerWord]
    exact assigned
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
    have same := Option.some.inj run
    rw [←same,storeDescriptorCache_descId]
    exact value

end RegisterDyadicState
end SSSP.Primitives
