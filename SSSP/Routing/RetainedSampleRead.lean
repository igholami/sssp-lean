import SSSP.Routing.RetainedSampleRecordColumns
import SSSP.Routing.RetainedPermutation

/-! Indexed sampling reads actual retained ID/permutation/graph columns. Graph
accessors occur only on the right side of the erased value theorem. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def readRetainedSampledEdge {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) n) (edgesOwned : ScalarArrayOwnership live edges)
    (permutation : RetainedPermutation capacity n live) (i : Fin n) : Comp (SampledEdgeRecord G) :=
  let shuffled:=permutation.readForward i
  let original:=readRetainedScalar edges edgesOwned shuffled.val
  let source:=input.readSource original.val
  let target:=input.readTarget original.val
  let weight:=input.readWeight original.val
  ⟨⟨original.val,source.val,target.val,weight.val⟩,
    shuffled.trace++original.trace++source.trace++target.trace++weight.trace⟩

@[simp] theorem readRetainedSampledEdge_val {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) n) (edgesOwned : ScalarArrayOwnership live edges)
    (permutation : RetainedPermutation capacity n live) (i : Fin n) :
    (readRetainedSampledEdge input edges edgesOwned permutation i).val=
      let original:=edges.cells[(permutation.asEquiv i).val]'(by rw [edges.size_eq];exact (permutation.asEquiv i).isLt)
      (⟨original,G.u original,G.v original,G.a original⟩ : SampledEdgeRecord G) :=by
  simp only [readRetainedSampledEdge,RetainedPermutation.readForward_val,readRetainedScalar_val,
    RetainedPivotInput.readSource_val,RetainedPivotInput.readTarget_val,RetainedPivotInput.readWeight_val]

@[simp] theorem readRetainedSampledEdge_cost {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) n) (edgesOwned : ScalarArrayOwnership live edges)
    (permutation : RetainedPermutation capacity n live) (i : Fin n) :
    (readRetainedSampledEdge input edges edgesOwned permutation i).cost=20 :=by
  unfold readRetainedSampledEdge
  simp only [Comp.cost,List.length_append]
  change (permutation.readForward i).cost+(readRetainedScalar edges edgesOwned _).cost+
    (input.readSource _).cost+(input.readTarget _).cost+(input.readWeight _).cost=20
  rw [RetainedPermutation.readForward_cost,readRetainedScalar_cost,RetainedPivotInput.readSource_cost,
    RetainedPivotInput.readTarget_cost,RetainedPivotInput.readWeight_cost]

end SSSP.Routing
