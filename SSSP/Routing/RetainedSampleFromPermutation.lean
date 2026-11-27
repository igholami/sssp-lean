import SSSP.Routing.RetainedSampleRecordConstruction
import SSSP.Routing.RetainedSampleRead

/-! Materialize the selected permutation prefix from actual owned graph/ID
columns. The List-valued paper object is only a decoded view of this returned
layout; the algorithm does not enumerate finRange to produce its records. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def buildRetainedSampleFromPermutation {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) n) (edgesOwned : ScalarArrayOwnership live edges)
    (permutation : RetainedPermutation capacity n live) (k : ℕ) (range : k≤n)
    (space : input.arena.cursor+4*(3+k)≤capacity) :
    Comp (RetainedSampleRecordConstruction G k input.arena live) :=
  buildRetainedSampleRecordColumns G input.arena live input.bounded input.disjoint k space
    (fun i=>readRetainedSampledEdge input edges edgesOwned permutation (Fin.castLE range i))

theorem buildRetainedSampleFromPermutation_cost {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) n) (edgesOwned : ScalarArrayOwnership live edges)
    (permutation : RetainedPermutation capacity n live) (k : ℕ) (range : k≤n)
    (space : input.arena.cursor+4*(3+k)≤capacity) :
    (buildRetainedSampleFromPermutation input edges edgesOwned permutation k range space).cost≤116*k+60 :=by
  unfold buildRetainedSampleFromPermutation
  simpa using buildRetainedSampleRecordColumns_cost G input.arena live input.bounded input.disjoint k space
    (fun i=>readRetainedSampledEdge input edges edgesOwned permutation (Fin.castLE range i)) 20
    (fun i=>le_of_eq (readRetainedSampledEdge_cost input edges edgesOwned permutation _))

private theorem castPermutation_apply {a b : ℕ} (equal : a=b)
    (permutation : Equiv.Perm (Fin a)) (i : Fin b) :
    (equal ▸ permutation) i=Fin.cast equal (permutation (Fin.cast equal.symm i)) :=by
  subst b
  rfl

/-- Proof-only paper decoding. Both the record list and input list are views
of actual scalar arrays, and are never executed by the sampler. -/
noncomputable def retainedSamplePaperView {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (edges : RetainedScalarArray capacity (Fin G.M) n) (edgesOwned : ScalarArrayOwnership live edges)
    (permutation : RetainedPermutation capacity n live) (k : ℕ) (range : k≤n)
    (space : input.arena.cursor+4*(3+k)≤capacity) : StoredSampleRecords G edges.cells.toList k :=by
  let output:=buildRetainedSampleFromPermutation input edges edgesOwned permutation k range space
  exact {
    input:=edges.cells
    input_eq:=rfl
    permutation:=edges.size_eq.symm ▸ permutation.asEquiv
    range:=by rw [edges.size_eq];exact range
    records:=output.val.columns.records
    records_eq:=by
      unfold RetainedSampleRecordColumns.records
      rw [List.map_map]
      apply List.map_congr_left
      intro i member
      dsimp only [output,buildRetainedSampleFromPermutation]
      rw [buildRetainedSampleRecordColumns_at]
      simp only [readRetainedSampledEdge_val,Function.comp_apply,sampledEdgeSpec]
      simp only [castPermutation_apply]
      all_goals rfl }

end SSSP.Routing
