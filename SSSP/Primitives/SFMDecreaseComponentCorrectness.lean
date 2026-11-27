import SSSP.Primitives.SFMComponentCorrectness
import SSSP.Primitives.SFMDecreaseMinimumCorrectness
import SSSP.Primitives.SFMRangeMinimumUpdate

/-! The actual decrease preserves a complete component invariant. The two
routing premises are structural consequences of the current interval
partition and its selected, disjoint dyadic nodes; neither supplies a cost. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem decrease_preserves_component_correct {capacity slots k : ℕ}
    {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (id : Fin slots) (high : Fin (slots+1)) (i : Fin slots) (value : RegisterKeyEntry k)
    (correct : ComponentCorrect state id high)
    (ownerMembership : (id.val ≤ i.val ∧ i.val < high.val) ↔ id=(state.descId i).val)
    (nodeMembership : ∀ j : Fin slots,id.val ≤ j.val → j.val < high.val →
      ((state.layout.lower.view (state.nodeOf.view j)).val ≤ i.val ∧
        i.val < (state.layout.upper.view (state.nodeOf.view j)).val ↔ state.nodeOf.view j=state.nodeOf.view i)) :
    ComponentCorrect (state.decrease i value).val id high := by
  let inside : Fin slots → Prop:=fun j=>id.val ≤ j.val ∧ j.val < high.val
  let keys : Fin slots → KeyEntry k:=fun j=>(state.keys.entry j).denote
  let old : KeyEntry k:=(state.descriptorMinimum.entry id).denote
  have oldAttained : ∃ j,inside j ∧ old=keys j := by
    obtain ⟨j,lower,upper,same⟩:=correct.attained
    exact ⟨j,⟨lower,upper⟩,same⟩
  have oldMinimum : ∀ j,inside j → old ≤ keys j:=fun j member=>correct.minimum j member.1 member.2
  have updatedMinimum:=sfm_attained_minimum_update inside keys old value.denote i oldAttained oldMinimum
  have keyUpdate : ∀ j : Fin slots,((state.decrease i value).val.keys.entry j).denote=
      Function.update keys i (min (keys i) value.denote) j := by
    intro j
    rw [decrease_key]
    by_cases same : j=i
    · subst j
      rw [Function.update_self,if_pos rfl]
    · rw [Function.update_of_ne same,if_neg same]
  have minimumUpdate : ((state.decrease i value).val.descriptorMinimum.entry id).denote=
      if inside i then min old value.denote else old := by
    rw [decrease_descriptor_minimum,←descId_val state i]
    by_cases selected : inside i
    · rw [if_pos (ownerMembership.mp selected),if_pos selected]
    · have other : id≠(state.descId i).val:=fun same=>selected (ownerMembership.mpr same)
      rw [if_neg other,if_neg selected]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [decrease_descriptorHigh] using correct.high_eq
  · intro j lower upper
    have member:=correct.member j lower upper
    change (state.layout.lower.view (state.nodeOf.view j)).val ≤ j.val ∧
      j.val < (state.layout.upper.view (state.nodeOf.view j)).val ∧
      NodeMinimumCorrect (state.decrease i value).val (state.nodeOf.view j)
    exact ⟨member.1,member.2.1,state.decrease_preserves_node_minimum i value (state.nodeOf.view j)
      member.2.2 (nodeMembership j lower upper)⟩
  · intro j lower upper
    rw [descId_val,decrease_nodeOf,decrease_nodeOwner,←descId_val]
    exact correct.owner j lower upper
  · obtain ⟨j,member,same⟩:=updatedMinimum.1
    refine ⟨j,member.1,member.2,?_⟩
    rw [minimumUpdate,keyUpdate]
    exact same
  · intro j lower upper
    rw [minimumUpdate,keyUpdate]
    exact updatedMinimum.2 j ⟨lower,upper⟩

end RegisterDyadicState
end SSSP.Primitives
