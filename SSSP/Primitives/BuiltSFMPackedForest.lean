import SSSP.Primitives.InitializedSFMPackedFrame

/-! Total physical packed-forest constructor. The branch unwraps the actual
returned forest; the impossible failure case is excluded by the derived
reservation proof. Geometry is retained only as erased correctness data. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] initializeSFMPackedFrame

structure BuiltSFMPackedForest {capacity slots : ℕ} (dimensions : SFMPackedDimensions slots)
    (parameters : SFMPackedComponentParameters) (k : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  allocation : RegisterDyadicAllocation slots k dimensions.nodes dimensions.padded dimensions.descriptorCapacity before live
  forest : SFMPackedFilled capacity slots k allocation.inventory
  geometry : PackedRoutingPrefix forest.state forest.roots parameters forest.componentCount ∧
    forest.state.layout.nodes=4*slots ∧ forest.state.layout.padded=2*slots ∧
    forest.componentCount ≤ slots ∧ slots ≤ forest.componentCount*parameters.width

noncomputable def buildSFMPackedForest {capacity slots k : ℕ}
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (widthBound : parameters.width≤2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live) (roots : SFMHandleColumn capacity slots (4*slots) live)
    (separated : [keys.finite.span,keys.positive.span,keys.negative.span,keys.index.span,roots.table.span].Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    Comp (BuiltSFMPackedForest dimensions parameters k before live) :=
  (Comp.invoke fun _=>initializeSFMPackedFrame dimensions parameters slotsPositive keysPositive widthBound before live
    bounded disjoint keys roots separated space).bindCertified fun output houtput=>
  (Comp.branchValue output.result).bindCertified fun chosen hchosen=>
    match found : chosen with
    | none=>by
      have same : output=(initializeSFMPackedFrame dimensions parameters slotsPositive keysPositive widthBound before live
          bounded disjoint keys roots separated space).val := houtput
      have success : output.result≠none := by
        rw [same]
        exact initializeSFMPackedFrame_success dimensions parameters slotsPositive keysPositive widthBound before live
          bounded disjoint keys roots separated space
      have empty : output.result=none := by simpa only [Comp.branchValue_val] using hchosen.symm
      exact False.elim (success empty)
    | some forest=>by
      have actual : output.result=some forest := by simpa only [Comp.branchValue_val] using hchosen.symm
      exact Comp.pure ⟨output.allocation,forest,output.geometry forest actual⟩

theorem buildSFMPackedForest_cost {capacity slots k : ℕ}
    (dimensions : SFMPackedDimensions slots) (parameters : SFMPackedComponentParameters)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (widthBound : parameters.width≤2*slots)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live) (roots : SFMHandleColumn capacity slots (4*slots) live)
    (separated : [keys.finite.span,keys.positive.span,keys.negative.span,keys.index.span,roots.table.span].Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    (buildSFMPackedForest dimensions parameters slotsPositive keysPositive widthBound before live
      bounded disjoint keys roots separated space).cost≤2355*slots+312 := by
  have budget:=initializeSFMPackedFrame_cost dimensions parameters slotsPositive keysPositive widthBound before live
    bounded disjoint keys roots separated space
  have success:=initializeSFMPackedFrame_success dimensions parameters slotsPositive keysPositive widthBound before live
    bounded disjoint keys roots separated space
  unfold buildSFMPackedForest
  simp only [Comp.bindCertified_cost,Comp.invoke_cost,Comp.branchValue_cost]
  split
  · have failed : (initializeSFMPackedFrame dimensions parameters slotsPositive keysPositive widthBound before live
        bounded disjoint keys roots separated space).val.result=none := by
      simpa only [Comp.invoke_val,Comp.branchValue_val] using
        (show (none : Option (SFMPackedFilled capacity slots k
          (initializeSFMPackedFrame dimensions parameters slotsPositive keysPositive widthBound before live bounded disjoint keys roots separated space).val.allocation.inventory))=_ from by assumption).symm
    exact False.elim (success failed)
  · simp only [Comp.pure_cost]
    omega

end SSSP.Primitives
