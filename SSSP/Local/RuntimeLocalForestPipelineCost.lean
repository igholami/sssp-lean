import SSSP.Local.RuntimeLocalForestPipeline
import SSSP.Local.RuntimeGlobalJoinForestSize
import SSSP.Local.RuntimePreparationDimensions

/-! Composition of the operation traces of the complete local forest pipeline. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] buildRuntimeLocalInnerPipeline buildRuntimeGlobalJoinForest
  buildRuntimeLocalGlobalExpansion buildRuntimeJoinPivots

theorem buildRuntimeLocalForestPipeline_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    let source := buildRuntimeLocalInnerPipeline G T hmst hlarge
    let N := source.val.source.source.computed.prepared.packing.arrays.inverse.size
    let B := source.val.source.source.computed.prepared.partition.size
    let A := source.val.source.source.radial.owners.pivotVertices.length
    let C := source.val.source.source.radial.owners.assignment.cutList.length
    let K := source.val.source.source.supportData.grid.grid.len
    (buildRuntimeLocalForestPipeline G T hmst hlarge).cost ≤ source.cost+6*G.n+
      7*B+(123+64*(Nat.clog 2 (26*L G.n+2)+1))*N+
      (20*treeQueryOverhead+72+32*(Nat.clog 2 (26*L G.n+2)+1))*C+7*A+
      2*K+119*(2*N+C)+3*(N+A)*ufB1 (N+A)+40*(N+A)+1+
      1100*treeQueryOverhead*(3*N+A+C+1)+1061*N+192*A+192*C+6 := by
  let source := buildRuntimeLocalInnerPipeline G T hmst hlarge
  let owners := source.val.source.source.radial.owners
  let pivots := buildRuntimeJoinPivots owners
  have hcuts : ∀e∈owners.assignment.cutList,e∈owners.decomp.cutEdges := by
    intro e he
    exact (buildRuntimeLocalInnerPipeline_cutList G T hmst hlarge e).mp he
  let global := buildRuntimeGlobalJoinForest source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  let joined := buildRuntimeLocalGlobalExpansion source.val.inner pivots.val global.val
  have hp := buildRuntimeJoinPivots_cost (data := owners)
  change pivots.cost≤6*G.n at hp
  have hN : 1≤source.val.source.source.computed.prepared.packing.arrays.inverse.size := by
    have hh := source.val.source.source.computed.prepared.packing.index
      ((localRadialParams G T owners.decomp).inNativeState ⟨0,(reducedGraph G T).n_pos⟩)
    have hhbound := hh.isLt
    omega
  have hA : pivots.val.inverse.size=owners.pivotVertices.length := by
    simpa only [Array.length_toList] using congrArg List.length pivots.val.inverse_eq
  have he := buildRuntimeGlobalJoinEvents_cost source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  have hf := buildRuntimeGlobalJoinForest_cost source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val (by omega)
  change global.cost≤_ at hf
  have hl := buildRuntimeGlobalJoinForest_records_length (packing := pivots.val)
    source.val.source.localData owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  change global.val.forest.records.length≤_ at hl
  have hj := buildRuntimeLocalGlobalExpansion_cost source.val.inner pivots.val global.val
  change joined.cost≤_ at hj
  have hcost : (buildRuntimeLocalForestPipeline G T hmst hlarge).cost=
      source.cost+pivots.cost+global.cost+joined.cost := by
    simp only [buildRuntimeLocalForestPipeline,Comp.cost,List.length_append]
    change source.cost+pivots.cost+global.cost+joined.cost=_
    rfl
  change _≤_
  rw [hcost]
  generalize hevent : (buildRuntimeGlobalJoinEvents source.val.source.source.supportData
    source.val.source.localData pivots.val owners.assignment.cutList hcuts hmst hlarge
    source.val.inner.global.val).cost = eventCost at he hf
  generalize hrecords : global.val.forest.records.length = recordCount at hl hj
  conv at he => rhs; rw [hA]
  conv at hf => rhs; rw [hA]
  conv at hj => rhs; rw [hA]
  dsimp only [source,owners] at hp he hf hl hj ⊢
  nlinarith
end SSSP.Local
