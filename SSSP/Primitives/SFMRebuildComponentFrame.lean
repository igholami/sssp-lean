import SSSP.Primitives.SFMComponentColumnFrame
import SSSP.Primitives.SFMFinishedDescriptorFrame
import SSSP.Primitives.SFMComponentRebuildStages
import SSSP.Primitives.SFMDescriptorIntervalGeometry

/-! A rebuild in a disjoint later key interval preserves the complete earlier
component invariant. The proof follows its actual appended stream, clipped
refresh and owner/cache finish, without replacing any returned columns. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem DescriptorRangeInside.excludes_member_before {capacity slots k : ℕ}
    {live : List (ScalarSpan capacity)} {state : RegisterDyadicState capacity slots k live}
    {lower upper cursor count : ℕ} {bounded : cursor+count≤ state.arena.contents.table.written}
    (inside : DescriptorRangeInside state lower upper cursor count bounded)
    (i : Fin slots) (correct : NodeMemberCorrect state i) (earlier : i.val<lower) :
    ¬DescriptorContains state cursor count (state.nodeOf.view i).val := by
  rintro ⟨j,start,finish,word⟩
  have readable : j<state.arena.contents.table.written := by omega
  have same : descriptorNodeAt state j readable=state.nodeOf.view i := by
    apply Fin.ext
    simpa only [descriptorNodeWord,dif_pos readable] using word
  have bounds:=inside j start finish
  rw [same] at bounds
  have member:=correct.1
  omega

theorem rebuildComponent_preserves_before {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id old : Fin slots) (high oldHigh : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (starts : base≤ id.val) (ends : high.val≤ base+2^height)
    (space : state.arena.contents.table.written+(2*height+1)≤ state.arenaCapacity)
    (correct : ComponentCorrect state old oldHigh) (earlier : oldHigh.val≤ id.val)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.rebuildComponent id high root fuel tree fuel_eq id.val high.val).val=some updated) :
    ComponentCorrect updated old oldHigh := by
  obtain ⟨stages⟩:=state.rebuildComponent_stages id high root fuel tree fuel_eq id.val high.val space updated run
  have lengths:=congrArg List.length stages.words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
  have countEq : stages.extended.arena.contents.table.written-state.arena.contents.table.written=
      (descriptorNodesReference state.layout.routing id.val high.val height root).length := by omega
  obtain ⟨insideBound,inside,covers⟩:=appendedDescriptor_geometry state stages.extended stages.arena_frame root
    id.val high.val height base tree starts ends stages.words
  have insideExtended : DescriptorRangeInside stages.extended id.val high.val state.arena.contents.table.written
      (stages.extended.arena.contents.table.written-state.arena.contents.table.written) stages.bounded := by
    simpa only [countEq] using inside
  have oldExtended:=stages.arena_frame.component_correct correct
  have oldRefreshed:=stages.extended.refreshDescriptorNodes_component_before id.val high.val
    state.arena.contents.table.written (stages.extended.arena.contents.table.written-state.arena.contents.table.written)
    stages.bounded old oldHigh oldExtended earlier stages.refreshed stages.refresh_run
  have writtenSame : stages.refreshed.arena.contents.table.written=stages.extended.arena.contents.table.written := by
    exact stages.refresh_frame.written_eq
  have refreshedBound : state.arena.contents.table.written+
      (stages.extended.arena.contents.table.written-state.arena.contents.table.written)≤ stages.refreshed.arena.contents.table.written := by
    rw [writtenSame]
    exact stages.bounded
  have insideRefreshed:=stages.refresh_frame.rangeInside id.val high.val state.arena.contents.table.written
    (stages.extended.arena.contents.table.written-state.arena.contents.table.written)
    stages.bounded refreshedBound insideExtended
  have beginAt : (stages.refreshed.arena.begin.view id).val=state.arena.contents.table.written := by
    exact (stages.refresh_frame.begin_word id).trans stages.begin_eq
  have endAt : (stages.refreshed.arena.finish.view id).val=stages.extended.arena.contents.table.written := by
    exact (stages.refresh_frame.finish_word id).trans stages.finish_eq
  have different : id≠old := by
    obtain ⟨i,lower,upper,_⟩:=correct.attained
    intro same
    have equal:=congrArg Fin.val same
    omega
  apply stages.refreshed.finishDescriptor_preserves_component id old high oldHigh different oldRefreshed updated stages.finish_run
  intro i lower upper
  rw [beginAt,endAt]
  exact insideRefreshed.excludes_member_before i (oldRefreshed.member i lower upper) (by omega)

end RegisterDyadicState
end SSSP.Primitives
