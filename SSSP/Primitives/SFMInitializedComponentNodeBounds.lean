import SSSP.Primitives.SFMComponentCorrectness
import SSSP.Primitives.SFMAppendedDescriptorContainment

/-! A newly initialized member points into its own actual routing tree's
preorder range, a numeric separation invariant for packed forward scans. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem initializeComponent_member_node_bounds {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (space : state.arena.contents.table.written+(2*height+1)≤ state.arenaCapacity)
    (nonempty : id.val<high.val) (starts : base≤ id.val) (ends : high.val≤ base+2^height)
    (i : Fin slots) (lower : id.val≤ i.val) (upper : i.val<high.val)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.initializeComponent id high root fuel tree fuel_eq).val=some updated) :
    root.val≤ (updated.nodeOf.view i).val ∧
      (updated.nodeOf.view i).val<root.val+(2*2^height-1) := by
  have rebuildRun : (state.rebuildComponent id high root fuel tree fuel_eq id.val high.val).val=some updated:=run
  obtain ⟨stages⟩:=state.rebuildComponent_stages id high root fuel tree fuel_eq id.val high.val space updated rebuildRun
  have lengths:=congrArg List.length stages.words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
  have countEq : stages.extended.arena.contents.table.written-state.arena.contents.table.written=
      (descriptorNodesReference state.layout.routing id.val high.val height root).length := by omega
  obtain ⟨geometryBound,inside,covers⟩:=appendedDescriptor_geometry state stages.extended stages.arena_frame root
    id.val high.val height base tree starts ends stages.words
  have insideActual : DescriptorRangeInside stages.extended id.val high.val state.arena.contents.table.written
      (stages.extended.arena.contents.table.written-state.arena.contents.table.written) stages.bounded := by
    simpa only [countEq] using inside
  have coversActual : DescriptorRangeCovers stages.extended id.val high.val state.arena.contents.table.written
      (stages.extended.arena.contents.table.written-state.arena.contents.table.written) stages.bounded := by
    simpa only [countEq] using covers
  have origin:=stages.extended.refreshDescriptorNodes_establishes_member_origin id.val high.val
    state.arena.contents.table.written (stages.extended.arena.contents.table.written-state.arena.contents.table.written)
    stages.bounded stages.valid insideActual i (coversActual i lower upper) stages.refreshed stages.refresh_run
  have belongs : DescriptorContains stages.extended state.arena.contents.table.written
      (descriptorNodesReference state.layout.routing id.val high.val height root).length
      (stages.refreshed.nodeOf.view i).val := by simpa only [countEq] using origin
  have bound:=appendedDescriptor_contains_preorder state stages.extended stages.arena_frame root
    id.val high.val base height (stages.refreshed.nodeOf.view i).val tree stages.words belongs
  have pointer:=(stages.refreshed.finishDescriptor_frame id high updated stages.finish_run).member_word i
  rw [pointer]
  exact bound

end RegisterDyadicState
end SSSP.Primitives
