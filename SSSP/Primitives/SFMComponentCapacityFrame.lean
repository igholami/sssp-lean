import SSSP.Primitives.SFMComponentRebuild
import SSSP.Primitives.SFMStateDescriptorFrame
import SSSP.Primitives.SFMFrameLayout
import SSSP.Primitives.SFMDescriptorRefreshCorrectness
import SSSP.Primitives.SFMDescriptorFinishFrame

/-! Descriptor rebuilding preserves the allocated unread reservation limit.
This follows from the actual mutation frames and requires no space or work
premise. The retained used-prefix counter may increase independently. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem rebuildComponent_arenaCapacity {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ) (updated : RegisterDyadicState capacity slots k live)
    (run : (state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some updated) :
    updated.arenaCapacity=state.arenaCapacity := by
  simp only [rebuildComponent,Comp.bindCertified_val,Comp.wordAdd_val,Nat.add_zero,
    Comp.bind_val',Comp.invoke_val,Comp.branchValue_val] at run
  split at run
  · simp only [Comp.pure_val,reduceCtorEq] at run
  · rename_i extended appendRun
    have arenaFrame := state.appendDescriptor_frame id root id.val high.val fuel tree fuel_eq extended appendRun
    simp only [Comp.bindCertified_val,Comp.wordLe_val,Comp.branchValue_val,
      Comp.wordSub_val,Comp.bind_val',Comp.invoke_val] at run
    split_ifs at run with safe
    · have growth : state.arena.contents.table.written≤extended.arena.contents.table.written := of_decide_eq_true safe
      have bound : state.arena.contents.table.written+
          (extended.arena.contents.table.written-state.arena.contents.table.written)≤extended.arena.contents.table.written := by omega
      change (match (extended.refreshDescriptorNodes clipLower clipUpper state.arena.contents.table.written
          (extended.arena.contents.table.written-state.arena.contents.table.written) bound).val with
        | none=>Comp.pure none
        | some refreshed=>Comp.invoke fun _=>refreshed.finishDescriptor id high).val=some updated at run
      split at run
      · simp only [Comp.pure_val,reduceCtorEq] at run
      · rename_i refreshed refreshRun
        have nodesFrame := extended.refreshDescriptorNodes_update clipLower clipUpper
          state.arena.contents.table.written (extended.arena.contents.table.written-state.arena.contents.table.written)
          bound refreshed refreshRun
        have finishRun : (refreshed.finishDescriptor id high).val=some updated := run
        have finalFrame := refreshed.finishDescriptor_frame id high updated finishRun
        have last : updated.arenaCapacity=refreshed.arenaCapacity := by
          rcases finalFrame with ⟨owned,owners,best,rfl⟩
          rcases owners with ⟨column,span,rfl⟩
          rfl
        have middle : refreshed.arenaCapacity=extended.arenaCapacity := by
          rcases nodesFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
          rfl
        have first : extended.arenaCapacity=state.arenaCapacity := by
          rcases arenaFrame with ⟨arena,hc,hb,hf,rfl⟩
          rfl
        exact last.trans (middle.trans first)
    · simp only [Comp.pure_val,reduceCtorEq] at run

end RegisterDyadicState
end SSSP.Primitives
