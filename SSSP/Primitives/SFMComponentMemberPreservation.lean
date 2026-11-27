import SSSP.Primitives.SFMDescriptorRefreshMemberPreservation
import SSSP.Primitives.SFMComponentRebuildStages
import SSSP.Primitives.SFMMemberFrame
import SSSP.Primitives.SFMComponentInitialization

/-! An executed component rebuild preserves all existing correct members.
This supplies the semantic frame needed by later packed initializers/splits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem rebuildComponent_preserves_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1)≤state.arenaCapacity)
    (i : Fin slots) (correct : NodeMemberCorrect state i)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some updated) :
    NodeMemberCorrect updated i := by
  obtain ⟨stages⟩:=state.rebuildComponent_stages id high root fuel tree fuel_eq clipLower clipUpper space updated run
  have extended:=stages.arena_frame.member_correct i correct
  have refreshed:=stages.extended.refreshDescriptorNodes_preserves_member clipLower clipUpper
    state.arena.contents.table.written
    (stages.extended.arena.contents.table.written-state.arena.contents.table.written)
    stages.bounded i stages.refreshed stages.refresh_run extended
  exact (stages.refreshed.finishDescriptor_frame id high updated stages.finish_run).member_correct i refreshed

theorem initializeComponent_preserves_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (space : state.arena.contents.table.written+(2*height+1)≤state.arenaCapacity)
    (i : Fin slots) (correct : NodeMemberCorrect state i)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.initializeComponent id high root fuel tree fuel_eq).val=some updated) :
    NodeMemberCorrect updated i := by
  exact state.rebuildComponent_preserves_member id high root fuel tree fuel_eq id.val high.val space i correct updated run

end RegisterDyadicState
end SSSP.Primitives
