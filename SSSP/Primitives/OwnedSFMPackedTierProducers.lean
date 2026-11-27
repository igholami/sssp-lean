import SSSP.Primitives.OwnedSFMPackedTier

/-! Actual producers for the original tier and proxy tiers. Proxy keys are
copied from the lower tier's loaded minima, including original indices. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] buildOwnedSFMPackedTier
  RegisterKeyColumns.initializePositionIndices

namespace OwnedSFMPackedTier
abbrev after {capacity slots k : ℕ} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (tier : OwnedSFMPackedTier dimensions parameters k before live) :=
  tier.forest.allocation.flags.after
abbrev inventory {capacity slots k : ℕ} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (tier : OwnedSFMPackedTier dimensions parameters k before live) :=
  tier.forest.allocation.inventory
abbrev bounded {capacity slots k : ℕ} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (tier : OwnedSFMPackedTier dimensions parameters k before live) :
    ∀span∈tier.inventory,span.limit≤tier.after.cursor := tier.forest.allocation.flags.sfm_live_bound
abbrev disjoint {capacity slots k : ℕ} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (tier : OwnedSFMPackedTier dimensions parameters k before live) :
    tier.inventory.Pairwise ScalarSpan.Disjoint := tier.forest.allocation.flags.owned.2

theorem cursor {capacity slots k : ℕ} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (tier : OwnedSFMPackedTier dimensions parameters k before live) :
    tier.after.cursor=before.cursor+50*slots+dimensions.descriptorCapacity+72 := by
  have first:=tier.keysAllocation.cursor
  have second:=tier.rootsAllocation.raw.sfm_cursor
  have third:=tier.forest.allocation.cursor
  dsimp only [after,SFMHandleAllocation.after] at *
  have nodes:=dimensions.nodes_eq
  omega
end OwnedSFMPackedTier

noncomputable def buildOriginalSFMPackedTier {capacity : ℕ} (slots : ℕ)
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (positive : 0<slots) (widthBound : parameters.width≤2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+5*(slots+3)+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    Comp (OwnedSFMPackedTier dimensions parameters slots before live) :=
  buildOwnedSFMPackedTier slots slots dimensions parameters positive positive widthBound before live bounded disjoint
    (fun allocation=>allocation.columns.initializePositionIndices (by rfl)) space

theorem buildOriginalSFMPackedTier_cost {capacity : ℕ} (slots : ℕ)
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (positive : 0<slots) (widthBound : parameters.width≤2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+5*(slots+3)+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    (buildOriginalSFMPackedTier slots dimensions parameters positive widthBound before live bounded disjoint space).cost≤2405*slots+401 := by
  unfold buildOriginalSFMPackedTier
  have bound:=buildOwnedSFMPackedTier_cost slots slots dimensions parameters positive positive widthBound before live bounded disjoint
    (fun allocation=>allocation.columns.initializePositionIndices (by rfl)) space
  simp only [RegisterKeyColumns.initializePositionIndices_cost] at bound
  omega

noncomputable def buildProxySFMPackedTier {capacity sourceSlots : ℕ}
    {sourceDimensions : SFMPackedDimensions sourceSlots} {sourceParameters : SFMPackedComponentParameters}
    {sourceBefore : ScalarArena capacity} {sourceLive : List (ScalarSpan capacity)}
    (k : ℕ) (source : BuiltSFMPackedForest sourceDimensions sourceParameters k sourceBefore sourceLive)
    (slots width : ℕ) (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (positive : 0<slots) (keysPositive : 0<k) (widthBound : parameters.width≤2*slots)
    (sourceBound : ∀j : ℕ,j<slots→j*width<sourceSlots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+5*(slots+3)+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    Comp (OwnedSFMPackedTier dimensions parameters k before live) :=
  buildOwnedSFMPackedTier slots k dimensions parameters positive keysPositive widthBound before live bounded disjoint
    (fun allocation=>fillSFMPackedProxyKeys source allocation.columns 0 0 slots width (by omega)
      (by intro j hj;simpa using sourceBound j hj)) space

theorem buildProxySFMPackedTier_cost {capacity sourceSlots : ℕ}
    {sourceDimensions : SFMPackedDimensions sourceSlots} {sourceParameters : SFMPackedComponentParameters}
    {sourceBefore : ScalarArena capacity} {sourceLive : List (ScalarSpan capacity)}
    (k : ℕ) (source : BuiltSFMPackedForest sourceDimensions sourceParameters k sourceBefore sourceLive)
    (slots width : ℕ) (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (positive : 0<slots) (keysPositive : 0<k) (widthBound : parameters.width≤2*slots)
    (sourceBound : ∀j : ℕ,j<slots→j*width<sourceSlots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+5*(slots+3)+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    (buildProxySFMPackedTier k source slots width dimensions parameters positive keysPositive widthBound sourceBound
      before live bounded disjoint space).cost≤2457*slots+400 := by
  unfold buildProxySFMPackedTier
  have bound:=buildOwnedSFMPackedTier_cost slots k dimensions parameters positive keysPositive widthBound before live bounded disjoint
    (fun allocation=>fillSFMPackedProxyKeys source allocation.columns 0 0 slots width (by omega)
      (by intro j hj;simpa using sourceBound j hj)) space
  have fillBound:=fillSFMPackedProxyKeys_cost source
    (initializeRegisterKeyColumns slots k keysPositive before live bounded disjoint (by omega)).val.columns
    0 0 slots width (by omega) (by intro j hj;simpa using sourceBound j hj)
  omega
end SSSP.Primitives
