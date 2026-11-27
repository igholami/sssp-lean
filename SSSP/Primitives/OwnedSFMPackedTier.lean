import SSSP.Primitives.BuiltSFMPackedForest
import SSSP.Primitives.SFMKeyIndexInitialization
import SSSP.Primitives.SFMPackedProxyFillProperties

/-! Allocate a tier's actual key/root columns, run its key producer, and feed
those returned columns into the checked packed-forest initializer. This is
the common executed stage used by the original and two proxy tiers. The key
producer's trace remains explicit in the generic cost statement. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] initializeRegisterKeyColumns initializeSFMHandleColumn buildSFMPackedForest

structure OwnedSFMPackedTier {capacity slots : ℕ} (dimensions : SFMPackedDimensions slots)
    (parameters : SFMPackedComponentParameters) (k : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  keysAllocation : RegisterKeyAllocation slots k before live
  keys : RegisterKeyColumns capacity slots k keysAllocation.inventory
  rootsAllocation : SFMHandleAllocation slots (4*slots) keysAllocation.after keysAllocation.inventory
  forest : BuiltSFMPackedForest dimensions parameters k rootsAllocation.after rootsAllocation.inventory

namespace RegisterDyadicAllocation

theorem cursor {capacity slots k nodes padded words : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)}
    (allocation : RegisterDyadicAllocation slots k nodes padded words before live) :
    allocation.flags.after.cursor=before.cursor+9*nodes+9*slots+words+57 := by
  have a:=allocation.routing.cursor
  have b:=allocation.nodeOf.raw.sfm_cursor
  have c:=allocation.nodeMinimum.cursor
  have d:=allocation.nodeOwner.raw.sfm_cursor
  have e:=allocation.high.raw.sfm_cursor
  have f:=allocation.minimum.cursor
  have g:=allocation.contents.cursor
  have h:=allocation.begin.raw.sfm_cursor
  have i:=allocation.finish.raw.sfm_cursor
  have j:=allocation.flags.sfm_cursor
  dsimp only [SFMHandleAllocation.after,SFMNodePrefixColumn.Allocation.after] at *
  omega

end RegisterDyadicAllocation

noncomputable def buildOwnedSFMPackedTier {capacity : ℕ} (slots k : ℕ)
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (slotsPositive : 0 < slots) (keysPositive : 0 < k) (widthBound : parameters.width ≤ 2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit ≤ before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (fill : (allocation : RegisterKeyAllocation slots k before live) →
      Comp (RegisterKeyColumns capacity slots k allocation.inventory))
    (space : before.cursor+5*(slots+3)+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57 ≤ capacity) :
    Comp (OwnedSFMPackedTier dimensions parameters k before live) := by
  let keys:=Comp.invoke fun _=>initializeRegisterKeyColumns slots k keysPositive before live bounded disjoint (by omega)
  let filled:=Comp.invoke fun _=>fill keys.val
  let roots:=Comp.invoke fun _=>initializeSFMHandleColumn slots (4*slots) (by omega)
    keys.val.after keys.val.inventory keys.val.bounded keys.val.disjoint (by rw [keys.val.cursor];omega)
  have embedding : keys.val.inventory ⊆ roots.val.inventory:=by intro span member;exact List.mem_cons_of_mem _ member
  let retainedKeys:=filled.val.inInventory embedding roots.val.liveDisjoint
  have separated : [retainedKeys.finite.span,retainedKeys.positive.span,retainedKeys.negative.span,
      retainedKeys.index.span,roots.val.column.table.span].Pairwise ScalarSpan.Disjoint := by
    change ([retainedKeys.finite.span,retainedKeys.positive.span,retainedKeys.negative.span,retainedKeys.index.span]++
      [roots.val.raw.table.span]).Pairwise ScalarSpan.Disjoint
    apply List.pairwise_append.mpr
    refine ⟨retainedKeys.disjoint,by simp,?_⟩
    intro span member other singleton
    have same : other=roots.val.raw.table.span:=List.mem_singleton.mp singleton
    subst other
    have prior : span∈keys.val.inventory:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl
      · exact filled.val.finite_owned.1
      · exact filled.val.positive_owned.1
      · exact filled.val.negative_owned.1
      · exact filled.val.index_owned.1
    exact Or.inl (roots.val.raw.old_before span prior)
  have forestSpace : roots.val.after.cursor+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57 ≤ capacity := by
    have rootCursor:=roots.val.raw.sfm_cursor
    have keyCursor:=keys.val.cursor
    dsimp only [SFMHandleAllocation.after] at rootCursor ⊢
    omega
  let forest:=Comp.invoke fun _=>buildSFMPackedForest dimensions parameters slotsPositive keysPositive widthBound
    roots.val.after roots.val.inventory roots.val.liveBound roots.val.liveDisjoint retainedKeys roots.val.column separated forestSpace
  exact {
    val:=⟨keys.val,filled.val,roots.val,forest.val⟩
    trace:=keys.trace++filled.trace++roots.trace++forest.trace }

theorem buildOwnedSFMPackedTier_cost {capacity : ℕ} (slots k : ℕ)
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (slotsPositive : 0 < slots) (keysPositive : 0 < k) (widthBound : parameters.width ≤ 2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit ≤ before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (fill : (allocation : RegisterKeyAllocation slots k before live) →
      Comp (RegisterKeyColumns capacity slots k allocation.inventory))
    (space : before.cursor+5*(slots+3)+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57 ≤ capacity) :
    (buildOwnedSFMPackedTier slots k dimensions parameters slotsPositive keysPositive widthBound before live
      bounded disjoint fill space).cost ≤
      2395*slots+398+
        (fill (initializeRegisterKeyColumns slots k keysPositive before live bounded disjoint (by omega)).val).cost := by
  unfold buildOwnedSFMPackedTier
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost:=rfl
  simp only [asCost,Comp.invoke_cost,initializeRegisterKeyColumns_cost,initializeSFMHandleColumn_cost]
  generalize hforest : (buildSFMPackedForest (capacity:=capacity) dimensions parameters slotsPositive keysPositive widthBound
    _ _ _ _ _ _ _ _).cost = forestCost
  have bound : forestCost ≤ 2355*slots+312 := by
    rw [← hforest]
    exact buildSFMPackedForest_cost dimensions parameters slotsPositive keysPositive widthBound _ _ _ _ _ _ _ _
  simp only [Comp.invoke_val] at *
  omega

end SSSP.Primitives
