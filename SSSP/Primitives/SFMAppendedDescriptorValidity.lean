import SSSP.Primitives.SFMDescriptorReadWords
import SSSP.Primitives.SFMStateDescriptorCorrectness
import SSSP.Primitives.SFMDescriptorRefreshSuccess

/-! The actual appended descriptor words satisfy the interval checks consumed
by refresh. This discharges those safety predicates from the populated tree. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem appendDescriptor_valid_result {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (root : Fin state.layout.nodes) (lower upper fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (space : state.arena.contents.table.written+(2*height+1)≤state.arenaCapacity)
    (upperBound : upper≤slots) :
    ∃ updated,(state.appendDescriptor id root lower upper fuel tree fuel_eq).val=some updated ∧
      ∃ bound : state.arena.contents.table.written+
          (updated.arena.contents.table.written-state.arena.contents.table.written)≤updated.arena.contents.table.written,
        DescriptorRangeValid updated state.arena.contents.table.written
          (updated.arena.contents.table.written-state.arena.contents.table.written) bound := by
  obtain ⟨updated,run,frame,words,beginAt,finishAt⟩ :=
    state.appendDescriptor_result id root lower upper fuel tree fuel_eq space
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  change arena.contents.words=state.arena.contents.words++
    (descriptorNodesReference state.layout.routing lower upper height root).map Fin.val at words
  have growth : state.arena.contents.table.written≤arena.contents.table.written := by
    have lengths := congrArg List.length words
    simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
    omega
  have bound : state.arena.contents.table.written+
      (arena.contents.table.written-state.arena.contents.table.written)≤arena.contents.table.written := by omega
  refine ⟨state.withArena arena hc hb hf,run,bound,?_⟩
  dsimp only [DescriptorRangeValid,withArena]
  intro j hj hu
  have readable : j<arena.contents.table.written := by omega
  have member := SFMNodePrefixColumn.appended_read_member state.arena.contents arena.contents
    (descriptorNodesReference state.layout.routing lower upper height root) words j hj readable
  obtain ⟨start,depth,hd,complete,hl,hh,hbase,hend⟩ := descriptorNodes_members
    state.layout.routing lower upper height root base tree _ member
  have bounds := complete.bounds
  have positive := Nat.two_pow_pos depth
  change (state.layout.routing.lower.view (arena.contents.read ⟨j,lt_of_lt_of_le readable arena.contents.table.written_le⟩ readable).val).val<
      (state.layout.routing.upper.view (arena.contents.read ⟨j,lt_of_lt_of_le readable arena.contents.table.written_le⟩ readable).val).val ∧
    (state.layout.routing.upper.view (arena.contents.read ⟨j,lt_of_lt_of_le readable arena.contents.table.written_le⟩ readable).val).val≤slots
  omega

end RegisterDyadicState
end SSSP.Primitives
