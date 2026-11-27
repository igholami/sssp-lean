import SSSP.Primitives.SFMComponentRebuildRouting
import SSSP.Primitives.SFMAppendedDescriptorValidity

/-! Erased witnesses for the actual intermediate states of a successful
rebuild. This shares correctness arguments about the executed stages; no
witness or semantic reconstruction is produced by the runtime algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

structure ComponentRebuildStages {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ) (finished : RegisterDyadicState capacity slots k live) where
  extended : RegisterDyadicState capacity slots k live
  refreshed : RegisterDyadicState capacity slots k live
  append_run : (state.appendDescriptor id root id.val high.val fuel tree fuel_eq).val=some extended
  arena_frame : ArenaOnlyUpdate state extended
  words : extended.arena.contents.words=state.arena.contents.words++
    (descriptorNodesReference state.layout.routing id.val high.val height root).map Fin.val
  begin_eq : (extended.arena.begin.view id).val=state.arena.contents.table.written
  finish_eq : (extended.arena.finish.view id).val=extended.arena.contents.table.written
  bounded : state.arena.contents.table.written+
    (extended.arena.contents.table.written-state.arena.contents.table.written) ≤ extended.arena.contents.table.written
  valid : DescriptorRangeValid extended state.arena.contents.table.written
    (extended.arena.contents.table.written-state.arena.contents.table.written) bounded
  refresh_run : (extended.refreshDescriptorNodes clipLower clipUpper state.arena.contents.table.written
    (extended.arena.contents.table.written-state.arena.contents.table.written) bounded).val=some refreshed
  refresh_frame : NodeColumnsUpdate extended refreshed
  finish_run : (refreshed.finishDescriptor id high).val=some finished

theorem rebuildComponent_stages {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1) ≤ state.arenaCapacity)
    (finished : RegisterDyadicState capacity slots k live)
    (run : (state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some finished) :
    Nonempty (ComponentRebuildStages state id high root fuel tree fuel_eq clipLower clipUpper finished) := by
  obtain ⟨extended,appendRun,arenaFrame,words,beginAt,finishAt⟩:=
    state.appendDescriptor_result id root id.val high.val fuel tree fuel_eq space
  obtain ⟨same,appendTwo,bounded,valid⟩:=
    state.appendDescriptor_valid_result id root id.val high.val fuel tree fuel_eq space (by omega)
  have equality : same=extended := Option.some.inj (appendTwo.symm.trans appendRun)
  subst same
  have growth : state.arena.contents.table.written ≤ extended.arena.contents.table.written := by omega
  simp only [rebuildComponent,Comp.bindCertified_val,Comp.wordAdd_val,Nat.add_zero,
    Comp.bind_val',Comp.invoke_val,Comp.branchValue_val] at run
  rw [appendRun] at run
  simp only [Comp.bindCertified_val,Comp.wordLe_val,Comp.branchValue_val,
    decide_eq_true growth,dite_true,Comp.wordSub_val,Comp.bind_val',Comp.invoke_val] at run
  split at run
  · simp only [Comp.pure_val,reduceCtorEq] at run
  · rename_i refreshed refreshRun
    have frame:=extended.refreshDescriptorNodes_update clipLower clipUpper state.arena.contents.table.written
      (extended.arena.contents.table.written-state.arena.contents.table.written) bounded refreshed refreshRun
    exact ⟨⟨extended,refreshed,appendRun,arenaFrame,words,beginAt,finishAt,bounded,valid,refreshRun,frame,run⟩⟩

end RegisterDyadicState
end SSSP.Primitives
