import SSSP.Primitives.SFMMinimumFoldSpec
import SSSP.Primitives.SFMNodeMinimumCorrectness

/-! Combining the actual descriptor fold with interval coverage. All premises
are semantic invariants of retained columns; the executed fold consumes only
its stored scalar node IDs and cached signed keys. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

/-- A proof-only name for the node ID read at a valid descriptor position. -/
def descriptorNodeAt {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (j : ℕ)
    (readable : j<state.arena.contents.table.written) : Fin state.layout.nodes :=
  (state.arena.contents.read ⟨j,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩ readable).val

theorem foldDescriptorNodes_interval_minimum {capacity slots k : ℕ}
    {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (id : Fin slots) (cursor count lower upper : ℕ) (positive : 0<count)
    (bounded : cursor+count≤state.arena.contents.table.written)
    (correct : ∀ j (hj : cursor≤j) (hi : j<cursor+count),
      NodeMinimumCorrect state (descriptorNodeAt state j (by omega)))
    (inside : ∀ j (hj : cursor≤j) (hi : j<cursor+count),
      lower≤(state.layout.lower.view (descriptorNodeAt state j (by omega))).val ∧
      (state.layout.upper.view (descriptorNodeAt state j (by omega))).val≤upper)
    (covers : ∀ i : Fin slots,lower ≤ i.val → i.val<upper →
      ∃ j,∃ hj : cursor≤j,∃ hi : j<cursor+count,
        (state.layout.lower.view (descriptorNodeAt state j (by omega))).val ≤ i.val ∧
        i.val<(state.layout.upper.view (descriptorNodeAt state j (by omega))).val) :
    ∃ best : RegisterKeyEntry k,(state.foldDescriptorNodes id cursor count none bounded).val.2=some best ∧
      (∃ i : Fin slots,lower ≤ i.val ∧ i.val<upper ∧best.denote=(state.keys.entry i).denote) ∧
      (∀ i : Fin slots,lower ≤ i.val → i.val<upper →best.denote≤(state.keys.entry i).denote) := by
  obtain ⟨best,run,⟨j,hj,hi,entry⟩,minimum⟩ := state.foldDescriptorNodes_minimum_spec id cursor count positive bounded
  have readable : j<state.arena.contents.table.written := by omega
  have he : best.denote=(state.nodeMinimum.entry (descriptorNodeAt state j readable)).denote := by
    unfold cachedDescriptorEntryReference at entry
    rw [dif_pos readable] at entry
    exact (Option.some.inj entry).symm
  obtain ⟨i,hil,hiu,value⟩ := (correct j hj hi).1
  have bounds := inside j hj hi
  refine ⟨best,run,⟨i,by omega,by omega,he.trans value⟩,?_⟩
  intro i hil hiu
  obtain ⟨j,hj,hi,hnl,hnu⟩ := covers i hil hiu
  have readable : j<state.arena.contents.table.written := by omega
  have entry : cachedDescriptorEntryReference state j=
      some (state.nodeMinimum.entry (descriptorNodeAt state j readable)).denote := by
    unfold cachedDescriptorEntryReference
    rw [dif_pos readable]
    rfl
  exact (minimum j _ hj hi entry).trans ((correct j hj hi).2 i hnl hnu)

end RegisterDyadicState
end SSSP.Primitives
