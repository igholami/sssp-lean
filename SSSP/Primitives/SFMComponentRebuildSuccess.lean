import SSSP.Primitives.SFMComponentRebuild
import SSSP.Primitives.SFMAppendedDescriptorValidity
import SSSP.Primitives.SFMDescriptorFinishCorrectness

/-! The executed one-component initializer succeeds from the complete routing
certificate and its linear descriptor-space reservation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem rebuildComponent_success {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1)≤state.arenaCapacity)
    (nonempty : id.val<high.val) (starts : base ≤ id.val) (ends : high.val≤base+2^height) :
    ∃ finished,(state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some finished := by
  obtain ⟨extended,appendRun,bound,valid⟩ := state.appendDescriptor_valid_result id root id.val high.val fuel tree fuel_eq space (by omega)
  obtain ⟨same,appendRunTwo,frame,nonemptyDescriptor⟩ :=
    state.appendDescriptor_nonempty_result id root id.val high.val fuel tree fuel_eq space nonempty starts ends
  have equality : same=extended := Option.some.inj (appendRunTwo.symm.trans appendRun)
  subst same
  have growth : state.arena.contents.table.written≤extended.arena.contents.table.written := by omega
  obtain ⟨refreshed,refreshRun,refreshFrame⟩ := extended.refreshDescriptorNodes_success clipLower clipUpper
    state.arena.contents.table.written (extended.arena.contents.table.written-state.arena.contents.table.written) bound valid
  have nonemptyRefreshed : (refreshed.arena.begin.view id).val<(refreshed.arena.finish.view id).val := by
    rcases refreshFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
    exact nonemptyDescriptor
  obtain ⟨finished,finishRun⟩ := refreshed.finishDescriptor_success id high nonemptyRefreshed
  refine ⟨finished,?_⟩
  simp only [rebuildComponent,Comp.bindCertified_val,Comp.wordAdd_val,Nat.add_zero,
    Comp.bind_val',Comp.invoke_val,Comp.branchValue_val]
  rw [appendRun]
  simp only [Comp.bindCertified_val,Comp.wordLe_val,Comp.branchValue_val,
    decide_eq_true growth,dite_true,Comp.wordSub_val,Comp.bind_val',Comp.invoke_val]
  rw [refreshRun]
  exact finishRun

end RegisterDyadicState
end SSSP.Primitives
