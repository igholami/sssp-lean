import SSSP.Primitives.SFMDescriptorRefreshBefore
import SSSP.Primitives.SFMComponentRebuildStages
import SSSP.Primitives.SFMMemberFrame

/-! A later clipped rebuild does not change earlier member handles. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem ArenaOnlyUpdate.member_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : ArenaOnlyUpdate before after) (i : Fin slots) :
    (after.nodeOf.view i).val=(before.nodeOf.view i).val := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  rfl

theorem rebuildComponent_member_before {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1)≤ state.arenaCapacity)
    (i : Fin slots) (earlier : i.val<clipLower)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some updated) :
    (updated.nodeOf.view i).val=(state.nodeOf.view i).val := by
  obtain ⟨stages⟩:=state.rebuildComponent_stages id high root fuel tree fuel_eq clipLower clipUpper space updated run
  have refreshed:=stages.extended.refreshDescriptorNodes_member_before clipLower clipUpper
    state.arena.contents.table.written (stages.extended.arena.contents.table.written-state.arena.contents.table.written)
    stages.bounded i earlier stages.refreshed stages.refresh_run
  exact (stages.refreshed.finishDescriptor_frame id high updated stages.finish_run).member_word i |>.trans
    (refreshed.trans (stages.arena_frame.member_word i))

end RegisterDyadicState
end SSSP.Primitives
