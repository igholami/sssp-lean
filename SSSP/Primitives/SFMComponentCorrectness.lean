import SSSP.Primitives.SFMInitializedComponentQuery
import SSSP.Primitives.SFMInitializedComponentMembers
import SSSP.Primitives.SFMComponentRebuildStages

/-! The component invariant relates the physical owner/member columns and
stored minimum to the same actual key interval. All fields are propositions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

structure ComponentCorrect {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (high : Fin (slots+1)) : Prop where
  high_eq : state.descriptorHigh.view id=high
  member : ∀ i : Fin slots,id.val≤ i.val→ i.val< high.val→ NodeMemberCorrect state i
  owner : ∀ i : Fin slots,id.val≤ i.val→ i.val< high.val→(state.descId i).val=id
  attained : ∃ i : Fin slots,id.val≤ i.val ∧ i.val< high.val ∧
    (state.descriptorMinimum.entry id).denote=(state.keys.entry i).denote
  minimum : ∀ i : Fin slots,id.val≤ i.val→ i.val< high.val→
    (state.descriptorMinimum.entry id).denote≤(state.keys.entry i).denote

theorem ArenaOnlyUpdate.keys_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} (frame : ArenaOnlyUpdate state updated) :
    updated.keys=state.keys := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  rfl

theorem NodeColumnsUpdate.keys_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate state updated) :
    updated.keys=state.keys := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem DescriptorFinishUpdate.keys_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (frame : DescriptorFinishUpdate state updated id high) : updated.keys=state.keys := by
  rcases frame with ⟨owned,owners,best,rfl⟩
  rcases owners with ⟨ownerColumn,span,rfl⟩
  rfl

theorem rebuildComponent_keys {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1)≤ state.arenaCapacity)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some updated) :
    updated.keys=state.keys := by
  obtain ⟨stages⟩:=state.rebuildComponent_stages id high root fuel tree fuel_eq clipLower clipUpper space updated run
  have finalFrame:=stages.refreshed.finishDescriptor_frame id high updated stages.finish_run
  exact finalFrame.keys_eq.trans (stages.refresh_frame.keys_eq.trans stages.arena_frame.keys_eq)

theorem initializeComponent_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (space : state.arena.contents.table.written+(2*height+1)≤ state.arenaCapacity)
    (nonempty : id.val< high.val) (starts : base≤ id.val) (ends : high.val≤ base+2^height)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.initializeComponent id high root fuel tree fuel_eq).val=some updated) :
    ComponentCorrect updated id high := by
  obtain ⟨other,otherRun,highEq,attained,minimum⟩:=state.initializeComponent_minimum id high root fuel tree fuel_eq
    space nonempty starts ends
  have same : other=updated:=Option.some.inj (otherRun.symm.trans run)
  subst other
  have rebuildRun : (state.rebuildComponent id high root fuel tree fuel_eq id.val high.val).val=some updated := by
    simpa only [initializeComponent] using run
  have keysEq:=state.rebuildComponent_keys id high root fuel tree fuel_eq id.val high.val space updated rebuildRun
  rw [←keysEq] at attained minimum
  exact ⟨highEq,
    fun i lower upper=>state.initializeComponent_member_correct id high root fuel tree fuel_eq space nonempty starts ends i lower upper updated run,
    fun i lower upper=>state.initializeComponent_owner id high root fuel tree fuel_eq space nonempty starts ends i lower upper updated run,
    attained,minimum⟩

theorem ComponentCorrect.findMin {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (correct : ComponentCorrect state id high) (i : Fin slots) (lower : id.val≤ i.val) (upper : i.val< high.val) :
    (∃ j : Fin slots,id.val≤ j.val ∧ j.val< high.val ∧
      (state.findMin i).val.denote=(state.keys.entry j).denote) ∧
    (∀ j : Fin slots,id.val≤ j.val→ j.val< high.val→(state.findMin i).val.denote≤(state.keys.entry j).denote) := by
  have owner:=correct.owner i lower upper
  have value : (state.findMin i).val=state.descriptorMinimum.entry id := by
    rw [findMin_val,←descId_val,owner]
  rw [value]
  exact ⟨correct.attained,correct.minimum⟩

end RegisterDyadicState
end SSSP.Primitives
