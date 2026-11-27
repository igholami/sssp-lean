import SSSP.Primitives.SFMComponentRebuild
import SSSP.Primitives.SFMDescriptorRefreshCorrectness
import SSSP.Primitives.SFMDescriptorFinishFrame

/-! Complete-component initialization preserves the populated physical routing
columns. This permits subsequent descriptor operations to reuse their handles. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem rebuildComponent_layout {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1)≤state.arenaCapacity)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some updated) :
    updated.layout=state.layout := by
  obtain ⟨extended,appendRun,arenaFrame,words,_,_⟩ :=
    state.appendDescriptor_result id root id.val high.val fuel tree fuel_eq space
  have growth : state.arena.contents.table.written≤extended.arena.contents.table.written := by
    have lengths := congrArg List.length words
    simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
    omega
  have bound : state.arena.contents.table.written+
      (extended.arena.contents.table.written-state.arena.contents.table.written)≤extended.arena.contents.table.written := by omega
  simp only [rebuildComponent,Comp.bindCertified_val,Comp.wordAdd_val,Nat.add_zero,
    Comp.bind_val',Comp.invoke_val,Comp.branchValue_val] at run
  rw [appendRun] at run
  simp only [Comp.bindCertified_val,Comp.wordLe_val,Comp.branchValue_val,
    decide_eq_true growth,dite_true,Comp.wordSub_val,Comp.bind_val',Comp.invoke_val] at run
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
    exact finalFrame.layout_eq.trans (nodesFrame.layout_eq.trans arenaFrame.layout_eq)

end RegisterDyadicState
end SSSP.Primitives
