import SSSP.Primitives.SFMComponentRebuild
import SSSP.Primitives.SFMStateDescriptorCost
import SSSP.Primitives.SFMAppendedDescriptorValidity
import SSSP.Primitives.SFMAppendedDescriptorWork
import SSSP.Primitives.SFMDescriptorFinishCorrectness

/-! Cost of the actual descriptor rebuild. The width term is proved from the
physical appended stream and disjoint interval geometry; the descriptor and
control overhead follows its two boundary paths. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem rebuildComponent_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1)≤state.arenaCapacity) :
    (state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).cost≤
      550*height+62*(clipUpper-clipLower)+240 := by
  obtain ⟨extended,appendRun,arenaFrame,words,beginAt,finishAt⟩ :=
    state.appendDescriptor_result id root id.val high.val fuel tree fuel_eq space
  obtain ⟨validExtended,validRun,bounded,valid⟩ :=
    state.appendDescriptor_valid_result id root id.val high.val fuel tree fuel_eq space (by omega)
  have same : validExtended=extended := Option.some.inj (validRun.symm.trans appendRun)
  subst validExtended
  let count := extended.arena.contents.table.written-state.arena.contents.table.written
  have lengths := congrArg List.length words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
  have countEq : count=(descriptorNodesReference state.layout.routing id.val high.val height root).length := by dsimp only [count];omega
  have countBound : count≤2*height+1 := by
    rw [countEq]
    exact (descriptorNodes_length state.layout.routing id.val high.val height root base tree).1
  have growth : state.arena.contents.table.written≤extended.arena.contents.table.written := by omega
  have workBound : descriptorRefreshWork extended clipLower clipUpper state.arena.contents.table.written count≤clipUpper-clipLower := by
    rw [countEq]
    exact appendedDescriptorWork_le state extended arenaFrame root id.val high.val height base clipLower clipUpper tree words
  obtain ⟨refreshed,refreshRun,refreshFrame⟩ := extended.refreshDescriptorNodes_success clipLower clipUpper
    state.arena.contents.table.written count bounded valid
  have appendBudget := state.appendDescriptor_cost id root id.val high.val fuel tree fuel_eq
  have refreshBudget := extended.refreshDescriptorNodes_cost clipLower clipUpper state.arena.contents.table.written count bounded valid
  have finishBudget : (refreshed.finishDescriptor id high).cost≤62*count+43 := by
    have h:=refreshed.finishDescriptor_cost id high
    have width : (refreshed.arena.finish.view id).val-(refreshed.arena.begin.view id).val=count := by
      rcases refreshFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
      change (extended.arena.finish.view id).val-(extended.arena.begin.view id).val=count
      rw [beginAt,finishAt]
    rw [width] at h
    exact h
  simp only [rebuildComponent,Comp.bindCertified_cost,Comp.bindCertified_val,Comp.wordAdd_cost,
    Comp.wordAdd_val,Nat.add_zero,Comp.bind_cost',Comp.bind_val',Comp.invoke_cost,Comp.invoke_val,
    Comp.branchValue_cost,Comp.branchValue_val,appendRun,Comp.wordLe_cost,Comp.wordLe_val,
    decide_eq_true growth,dite_true,Comp.wordSub_cost,Comp.wordSub_val]
  change 1+((1+(state.appendDescriptor id root id.val high.val fuel tree fuel_eq).cost)+
    (1+(1+(1+(1+((1+(extended.refreshDescriptorNodes clipLower clipUpper state.arena.contents.table.written count bounded).cost)+
      (1+(match (extended.refreshDescriptorNodes clipLower clipUpper state.arena.contents.table.written count bounded).val with
        | none=>Comp.pure none
        | some finished=>Comp.invoke fun _=>finished.finishDescriptor id high).cost)))))))≤_
  rw [refreshRun]
  simp only [Comp.invoke_cost]
  omega

end RegisterDyadicState
end SSSP.Primitives
