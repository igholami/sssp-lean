import SSSP.Routing.RetainedSampleRead

/-! Sample from the cached used prefix of a larger permanently allocated ID
column. The bounds cast changes only the erased Fin proof, not the index
register. No prefix copy, fresh prefix span, or List.take executes. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def readRetainedPrefixSampledEdge {capacity n m : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) m) (edgesOwned : ScalarArrayOwnership live edges)
    (used : n≤m) (permutation : RetainedPermutation capacity n live) (i : Fin n) : Comp (SampledEdgeRecord G) :=
  let shuffled:=permutation.readForward i
  let original:=readRetainedScalar edges edgesOwned (Fin.castLE used shuffled.val)
  let source:=input.readSource original.val
  let target:=input.readTarget original.val
  let weight:=input.readWeight original.val
  ⟨⟨original.val,source.val,target.val,weight.val⟩,
    shuffled.trace++original.trace++source.trace++target.trace++weight.trace⟩

@[simp] theorem readRetainedPrefixSampledEdge_val {capacity n m : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) m) (edgesOwned : ScalarArrayOwnership live edges)
    (used : n≤m) (permutation : RetainedPermutation capacity n live) (i : Fin n) :
    (readRetainedPrefixSampledEdge input edges edgesOwned used permutation i).val=
      let original:=edges.cells[(permutation.asEquiv i).val]'
        (by rw [edges.size_eq];exact (permutation.asEquiv i).isLt.trans_le used)
      (⟨original,G.u original,G.v original,G.a original⟩ : SampledEdgeRecord G) :=by
  simp only [readRetainedPrefixSampledEdge,RetainedPermutation.readForward_val,readRetainedScalar_val,
    RetainedPivotInput.readSource_val,RetainedPivotInput.readTarget_val,RetainedPivotInput.readWeight_val,
    Fin.val_castLE]

@[simp] theorem readRetainedPrefixSampledEdge_cost {capacity n m : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) m) (edgesOwned : ScalarArrayOwnership live edges)
    (used : n≤m) (permutation : RetainedPermutation capacity n live) (i : Fin n) :
    (readRetainedPrefixSampledEdge input edges edgesOwned used permutation i).cost=20 :=by
  unfold readRetainedPrefixSampledEdge
  simp only [Comp.cost,List.length_append]
  change (permutation.readForward i).cost+(readRetainedScalar edges edgesOwned _).cost+
    (input.readSource _).cost+(input.readTarget _).cost+(input.readWeight _).cost=20
  rw [RetainedPermutation.readForward_cost,readRetainedScalar_cost,RetainedPivotInput.readSource_cost,
    RetainedPivotInput.readTarget_cost,RetainedPivotInput.readWeight_cost]

end SSSP.Routing
