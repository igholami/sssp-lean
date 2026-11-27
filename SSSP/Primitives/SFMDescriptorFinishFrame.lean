import SSSP.Primitives.SFMFrameLayout
import SSSP.Primitives.SFMDescriptorFinishCorrectness

/-! Frame relation of the actual owner fold followed by the actual cache store. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

def DescriptorFinishUpdate {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (before after : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1)) : Prop :=
  ∃ owned,OwnerOnlyUpdate before owned ∧ ∃ best,
    after=(owned.storeDescriptorCache id high best).val

theorem DescriptorFinishUpdate.layout_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (frame : DescriptorFinishUpdate before after id high) : after.layout=before.layout := by
  rcases frame with ⟨owned,owners,best,rfl⟩
  exact (storeDescriptorCache_layout owned id high best).trans owners.layout_eq

theorem finishDescriptor_frame {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.finishDescriptor id high).val=some updated) :
    DescriptorFinishUpdate state updated id high := by
  let start := (state.arena.begin.view id).val
  let finish := (state.arena.finish.view id).val
  let width := finish-start
  have bounded : start+width≤state.arena.contents.table.written := by
    have valid := state.arena.interval id.val id.isLt
    change start≤finish ∧ finish≤state.arena.contents.table.written at valid
    dsimp only [width]
    omega
  let folded := (state.foldDescriptorNodes id start width none bounded).val
  have owners := state.foldDescriptorNodes_ownerOnly id start width none bounded
  change OwnerOnlyUpdate state folded.1 at owners
  simp only [finishDescriptor,Comp.bindCertified_val,Comp.invoke_val,SFMHandleColumn.read_val,
    Comp.wordSub_val,Comp.bind_val',Comp.branchValue_val] at run
  change (match folded.2 with
    | none=>Comp.pure none
    | some best=>Comp.bind (folded.1.storeDescriptorCache id high best)
        (fun installed=>Comp.pure (some installed))).val=some updated at run
  cases found : folded.2 with
  | none => simp only [found,Comp.pure_val,reduceCtorEq] at run
  | some best =>
    simp only [found,Comp.bind_val',Comp.pure_val] at run
    exact ⟨folded.1,owners,best,(Option.some.inj run).symm⟩

end RegisterDyadicState
end SSSP.Primitives
