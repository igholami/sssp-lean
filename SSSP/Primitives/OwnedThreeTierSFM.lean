import SSSP.Primitives.OwnedSFMPackedTierProducers

/-! Actual three-tier construction. Each proxy layer reads minima from the
returned preceding layer and stores the complete signed payload/original ID.
All live allocations remain retained; reserved descriptor capacity is unread. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] buildOriginalSFMPackedTier buildProxySFMPackedTier

structure OwnedThreeTierSFM {capacity n m t : ℕ}
    (firstDimensions : SFMPackedDimensions n) (middleDimensions : SFMPackedDimensions m)
    (topDimensions : SFMPackedDimensions t)
    (firstParameters middleParameters topParameters : SFMPackedComponentParameters)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  first : OwnedSFMPackedTier firstDimensions firstParameters n before live
  middle : OwnedSFMPackedTier middleDimensions middleParameters n first.after first.inventory
  top : OwnedSFMPackedTier topDimensions topParameters n middle.after middle.inventory

noncomputable def buildOwnedThreeTierSFM {capacity : ℕ} (n m t : ℕ)
    (firstDimensions : SFMPackedDimensions n) (middleDimensions : SFMPackedDimensions m)
    (topDimensions : SFMPackedDimensions t)
    (firstParameters middleParameters topParameters : SFMPackedComponentParameters)
    (nPositive : 0<n) (mPositive : 0<m) (tPositive : 0<t)
    (firstWidth : firstParameters.width≤2*n) (middleWidth : middleParameters.width≤2*m)
    (topWidth : topParameters.width≤2*t)
    (middleSources : ∀j : ℕ,j<m→j*firstParameters.width<n)
    (topSources : ∀j : ℕ,j<t→j*middleParameters.width<m)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+(50*n+firstDimensions.descriptorCapacity+72)+
      (50*m+middleDimensions.descriptorCapacity+72)+(50*t+topDimensions.descriptorCapacity+72)≤capacity) :
    Comp (OwnedThreeTierSFM firstDimensions middleDimensions topDimensions
      firstParameters middleParameters topParameters before live) := by
  have firstSpace : before.cursor+5*(n+3)+9*firstDimensions.nodes+9*n+firstDimensions.descriptorCapacity+57≤capacity := by
    rw [firstDimensions.nodes_eq]
    omega
  let first:=Comp.invoke fun _=>buildOriginalSFMPackedTier n firstDimensions firstParameters nPositive
    firstWidth before live bounded disjoint firstSpace
  have middleSpace : first.val.after.cursor+5*(m+3)+9*middleDimensions.nodes+9*m+middleDimensions.descriptorCapacity+57≤capacity := by
    rw [first.val.cursor,middleDimensions.nodes_eq]
    omega
  let middle:=Comp.invoke fun _=>buildProxySFMPackedTier n first.val.forest m firstParameters.width
    middleDimensions middleParameters mPositive nPositive middleWidth middleSources
    first.val.after first.val.inventory first.val.bounded first.val.disjoint middleSpace
  have topSpace : middle.val.after.cursor+5*(t+3)+9*topDimensions.nodes+9*t+topDimensions.descriptorCapacity+57≤capacity := by
    rw [middle.val.cursor,first.val.cursor,topDimensions.nodes_eq]
    omega
  let top:=Comp.invoke fun _=>buildProxySFMPackedTier n middle.val.forest t middleParameters.width
    topDimensions topParameters tPositive nPositive topWidth topSources
    middle.val.after middle.val.inventory middle.val.bounded middle.val.disjoint topSpace
  exact ⟨⟨first.val,middle.val,top.val⟩,first.trace++middle.trace++top.trace⟩

theorem buildOwnedThreeTierSFM_cost {capacity : ℕ} (n m t : ℕ)
    (firstDimensions : SFMPackedDimensions n) (middleDimensions : SFMPackedDimensions m)
    (topDimensions : SFMPackedDimensions t)
    (firstParameters middleParameters topParameters : SFMPackedComponentParameters)
    (nPositive : 0<n) (mPositive : 0<m) (tPositive : 0<t)
    (firstWidth : firstParameters.width≤2*n) (middleWidth : middleParameters.width≤2*m)
    (topWidth : topParameters.width≤2*t)
    (middleSources : ∀j : ℕ,j<m→j*firstParameters.width<n)
    (topSources : ∀j : ℕ,j<t→j*middleParameters.width<m)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+(50*n+firstDimensions.descriptorCapacity+72)+
      (50*m+middleDimensions.descriptorCapacity+72)+(50*t+topDimensions.descriptorCapacity+72)≤capacity) :
    (buildOwnedThreeTierSFM n m t firstDimensions middleDimensions topDimensions
      firstParameters middleParameters topParameters nPositive mPositive tPositive firstWidth middleWidth topWidth
      middleSources topSources before live bounded disjoint space).cost≤2405*n+2457*m+2457*t+1204 := by
  unfold buildOwnedThreeTierSFM
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost:=rfl
  simp only [asCost,Comp.invoke_cost]
  generalize hfirst : (buildOriginalSFMPackedTier n firstDimensions firstParameters nPositive firstWidth before live bounded disjoint _).cost=firstCost
  have firstBound : firstCost≤2405*n+401 := by rw [←hfirst];apply buildOriginalSFMPackedTier_cost
  generalize hmiddle : (buildProxySFMPackedTier n _ m firstParameters.width middleDimensions middleParameters mPositive nPositive middleWidth middleSources
    _ _ _ _ _).cost=middleCost
  have middleBound : middleCost≤2457*m+400 := by rw [←hmiddle];apply buildProxySFMPackedTier_cost
  generalize htop : (buildProxySFMPackedTier n _ t middleParameters.width topDimensions topParameters tPositive nPositive topWidth topSources
    _ _ _ _ _).cost=topCost
  have topBound : topCost≤2457*t+400 := by rw [←htop];apply buildProxySFMPackedTier_cost
  omega

end SSSP.Primitives
