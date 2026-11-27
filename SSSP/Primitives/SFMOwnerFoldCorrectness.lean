import SSSP.Primitives.SFMDescriptorFold

/-! The owner fold changes exactly its scalar owner column. This relation
keeps readonly routing, prefix contents and cached minima tied to the actual
input frame while the owner writes are threaded through the loop. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

def OwnerOnlyUpdate {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (before after : RegisterDyadicState capacity slots k live) : Prop :=
  ∃ owners : SFMHandleColumn capacity before.layout.nodes slots live,
    ∃ span : owners.table.span=before.nodeOwner.table.span,
      after=before.withNodeOwners owners span

theorem OwnerOnlyUpdate.refl {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) : OwnerOnlyUpdate state state :=
  ⟨state.nodeOwner,rfl,rfl⟩

theorem OwnerOnlyUpdate.trans {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {first middle last : RegisterDyadicState capacity slots k live}
    (left : OwnerOnlyUpdate first middle) (right : OwnerOnlyUpdate middle last) :
    OwnerOnlyUpdate first last := by
  rcases left with ⟨one,hone,rfl⟩
  rcases right with ⟨two,htwo,rfl⟩
  exact ⟨two,htwo.trans hone,rfl⟩

theorem foldDescriptorNodes_ownerOnly {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (cursor remaining : ℕ) (best : Option (RegisterKeyEntry k))
    (bounded : cursor+remaining≤state.arena.contents.table.written) :
    OwnerOnlyUpdate state (state.foldDescriptorNodes id cursor remaining best bounded).val.1 := by
  rw [foldDescriptorNodes]
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val]
  split_ifs with stop
  · exact OwnerOnlyUpdate.refl state
  · have positive : 0<remaining := by
      have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
      omega
    have readable : cursor<state.arena.contents.table.written := by omega
    let index : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
    let node := (state.arena.contents.read index readable).val
    let owners := (state.nodeOwner.write node id).val
    let updated := state.withNodeOwners owners (SFMHandleColumn.write_span _ _ _)
    let nextBest := (foldCachedMinimum best (state.nodeMinimum.read node).val).val
    have room : cursor+1+(remaining-1)≤updated.arena.contents.table.written := by
      change cursor+1+(remaining-1)≤state.arena.contents.table.written
      omega
    change OwnerOnlyUpdate state
      (updated.foldDescriptorNodes id (cursor+1) (remaining-1) (some nextBest) room).val.1
    have first : OwnerOnlyUpdate state updated := ⟨owners,SFMHandleColumn.write_span _ _ _,rfl⟩
    exact first.trans (foldDescriptorNodes_ownerOnly updated id (cursor+1) (remaining-1) (some nextBest) room)
termination_by remaining
decreasing_by omega

/-- Erased reference read. It is not an executable callback or allocated
lookup table: the implementation reads both physical scalar columns itself. -/
noncomputable def cachedDescriptorEntryReference {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (cursor : ℕ) : Option (KeyEntry k) :=
  if readable : cursor<state.arena.contents.table.written then
    let index : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
    let node := (state.arena.contents.read index readable).val
    some (state.nodeMinimum.entry node).denote
  else none

theorem OwnerOnlyUpdate.cachedEntries {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (update : OwnerOnlyUpdate before after) :
    cachedDescriptorEntryReference after=cachedDescriptorEntryReference before := by
  rcases update with ⟨owners,span,rfl⟩
  rfl

end RegisterDyadicState
end SSSP.Primitives
