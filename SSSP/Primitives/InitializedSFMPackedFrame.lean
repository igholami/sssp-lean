import SSSP.Primitives.SFMPackedAllocation
import SSSP.Primitives.SFMPackedFillSuccess
import SSSP.Primitives.SFMPackedFillCost
import SSSP.Primitives.SFMPackedFillRouting

/-! Allocate and initialize one packed forest using caller-owned key/root
columns. The root column is an existing distinct scalar reservation; it is
retained through the new allocations. All descriptors are built by the
forward loop, and the reservation starts unread rather than fully filled. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] allocateSFMPackedFrame allocateRegisterDyadicStateWithSize
  allocateRegisterDyadicState

structure InitializedSFMPackedFrame {capacity slots : ℕ} (dimensions : SFMPackedDimensions slots)
    (parameters : SFMPackedComponentParameters) (k : ℕ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  allocation : RegisterDyadicAllocation slots k dimensions.nodes dimensions.padded
    dimensions.descriptorCapacity before live
  result : Option (SFMPackedFilled capacity slots k allocation.inventory)
  geometry : ∀ forest,result=some forest →
    PackedRoutingPrefix forest.state forest.roots parameters forest.componentCount ∧
      forest.state.layout.nodes=4*slots ∧ forest.state.layout.padded=2*slots ∧
      forest.componentCount ≤ slots ∧ slots ≤ forest.componentCount*parameters.width

noncomputable def initializeSFMPackedFrame {capacity slots k : ℕ}
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (widthBound : parameters.width≤2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live) (roots : SFMHandleColumn capacity slots (4*slots) live)
    (separated : [keys.finite.span,keys.positive.span,keys.negative.span,keys.index.span,roots.table.span].Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    Comp (InitializedSFMPackedFrame dimensions parameters k before live) := by
  let allocated := Comp.invoke fun _=>allocateSFMPackedFrame dimensions slotsPositive keysPositive before live
    bounded disjoint keys space
  let frame := allocated.val.state
  let a := allocated.val.allocation
  have included : live⊆a.inventory := by
    intro span member
    rw [RegisterDyadicAllocation.inventory_eq]
    exact List.mem_append_right _ member
  let retainedRoots := roots.inInventory included a.flags.owned.2
  have nodes : frame.layout.nodes=4*slots := allocated.val.nodes_eq.trans dimensions.nodes_eq
  have padded : frame.layout.padded=2*slots := allocated.val.padded_eq.trans dimensions.padded_eq
  let initialized := Comp.invoke fun _=>fillSFMPackedComponents frame retainedRoots parameters dimensions.sizeWord
    0 0 0 dimensions.sizeWord_eq nodes padded widthBound (by simp) (by simp)
  exact {
    val := {
      allocation := a
      result := initialized.val
      geometry := by
        intro forest run
        exact fillSFMPackedComponents_routing frame retainedRoots parameters dimensions.sizeWord 0 0 0
          dimensions.sizeWord_eq nodes padded widthBound (by simp) (by simp) (Nat.zero_le slots)
          (PackedRoutingPrefix.empty frame retainedRoots parameters) forest run }
    trace := allocated.trace++initialized.trace }

theorem initializeSFMPackedFrame_success {capacity slots k : ℕ}
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (widthBound : parameters.width≤2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live) (roots : SFMHandleColumn capacity slots (4*slots) live)
    (separated : [keys.finite.span,keys.positive.span,keys.negative.span,keys.index.span,roots.table.span].Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    let output := (initializeSFMPackedFrame dimensions parameters slotsPositive keysPositive widthBound before live
      bounded disjoint keys roots separated space).val
    output.result≠none := by
  let allocated := (Comp.invoke fun _=>allocateSFMPackedFrame dimensions slotsPositive keysPositive before live
    bounded disjoint keys space).val
  let frame := allocated.state
  let a := allocated.allocation
  have included : live⊆a.inventory := by
    intro span member
    rw [RegisterDyadicAllocation.inventory_eq]
    exact List.mem_append_right _ member
  let retainedRoots := roots.inInventory included a.flags.owned.2
  have nodes : frame.layout.nodes=4*slots := allocated.nodes_eq.trans dimensions.nodes_eq
  have padded : frame.layout.padded=2*slots := allocated.padded_eq.trans dimensions.padded_eq
  have used : frame.arena.contents.table.written≤0*(2*parameters.height+1) := by
    rw [allocated.empty]
    omega
  have success := fillSFMPackedComponents_success dimensions frame retainedRoots parameters dimensions.sizeWord
    0 0 0 dimensions.sizeWord_eq nodes padded widthBound (by simp) (by simp) allocated.reserved_eq used
  unfold initializeSFMPackedFrame
  exact success

theorem initializeSFMPackedFrame_cost {capacity slots k : ℕ}
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (widthBound : parameters.width≤2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live) (roots : SFMHandleColumn capacity slots (4*slots) live)
    (separated : [keys.finite.span,keys.positive.span,keys.negative.span,keys.index.span,roots.table.span].Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    (initializeSFMPackedFrame dimensions parameters slotsPositive keysPositive widthBound before live
      bounded disjoint keys roots separated space).cost≤2355*slots+310 := by
  let allocated := (Comp.invoke fun _=>allocateSFMPackedFrame dimensions slotsPositive keysPositive before live
    bounded disjoint keys space).val
  let frame := allocated.state
  let a := allocated.allocation
  have included : live⊆a.inventory := by
    intro span member
    rw [RegisterDyadicAllocation.inventory_eq]
    exact List.mem_append_right _ member
  let retainedRoots := roots.inInventory included a.flags.owned.2
  have nodes : frame.layout.nodes=4*slots := allocated.nodes_eq.trans dimensions.nodes_eq
  have padded : frame.layout.padded=2*slots := allocated.padded_eq.trans dimensions.padded_eq
  have used : frame.arena.contents.table.written≤0*(2*parameters.height+1) := by
    rw [allocated.empty]
    omega
  have loopBudget := fillSFMPackedComponents_cost dimensions frame retainedRoots parameters dimensions.sizeWord
    0 0 0 dimensions.sizeWord_eq nodes padded widthBound (by simp) (by simp) allocated.reserved_eq used
  have active : 0<dimensions.sizeWord := by rw [dimensions.sizeWord_eq];exact slotsPositive
  rw [if_pos active] at loopBudget
  have linearLoop : (fillSFMPackedComponents frame retainedRoots parameters dimensions.sizeWord 0 0 0
      dimensions.sizeWord_eq nodes padded widthBound (by simp) (by simp)).cost≤1995*slots+2 := by
    simp only [Nat.sub_zero] at loopBudget
    omega
  let allocationRun := Comp.invoke fun _=>allocateSFMPackedFrame dimensions slotsPositive keysPositive before live
    bounded disjoint keys space
  let fillRun := Comp.invoke fun _=>fillSFMPackedComponents frame retainedRoots parameters dimensions.sizeWord
    0 0 0 dimensions.sizeWord_eq nodes padded widthBound (by simp) (by simp)
  unfold initializeSFMPackedFrame
  change (allocationRun.trace++fillRun.trace).length≤_
  rw [List.length_append]
  change allocationRun.cost+fillRun.cost≤_
  dsimp only [allocationRun,fillRun]
  rw [Comp.invoke_cost,Comp.invoke_cost,allocateSFMPackedFrame_cost]
  omega

end SSSP.Primitives
