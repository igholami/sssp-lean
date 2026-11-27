import SSSP.Local.RuntimeLocalForestPipelineCost
import SSSP.Local.RuntimeLocalInnerPipelineCost

/-! Full actual local forest cost before the elementary logarithm simplification. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] buildRuntimeLocalInnerPipeline buildStoredLocalTypeIPrelude
  buildStoredLocalNamedSupports buildRuntimeLocalForestPipeline

theorem buildRuntimeLocalForestPipeline_linear_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    let owners := (buildStoredLocalNamedSupports G T).val.radial.owners
    ((buildRuntimeLocalForestPipeline G T hmst hlarge).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+823000+
        416*((Nat.clog 2 (26*L G.n+2)+1 : ℕ) : ℝ)+
        258*(runtimeSeparateSteps G T owners : ℝ)+24*(Nat.clog 2 (localB G.n+2) : ℝ)+
        128*((Nat.clog 2 (runtimeSeparateSteps G T owners+3)+1 : ℕ) : ℝ))*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+162780*(G.n : ℝ)*tau G.n+12 := by
  let source := buildRuntimeLocalInnerPipeline G T hmst hlarge
  let N := source.val.source.source.computed.prepared.packing.arrays.inverse.size
  let B := source.val.source.source.computed.prepared.partition.size
  let owners := source.val.source.source.radial.owners
  let A := owners.pivotVertices.length
  let C := owners.assignment.cutList.length
  let K := source.val.source.source.supportData.grid.grid.len
  let q := Nat.clog 2 (26*L G.n+2)+1
  have hnamed : source.val.source.source=(buildStoredLocalNamedSupports G T).val := by
    unfold source buildRuntimeLocalInnerPipeline buildStoredLocalTypeIPrelude
    simp only [Comp.bind_val',Comp.pure_val]
  have hN : N≤4*G.n := source.val.source.source.computed.prepared.packed_size_le
  have hB : B≤N := source.val.source.source.computed.prepared.blocks_le_packed
  have hA : A≤G.n := owners.pivots_length_le
  have hC : C≤G.n := owners.cuts_length_le
  have hK : K≤216*G.n := by
    dsimp only [K]
    rw [hnamed]
    exact (buildStoredLocalNamedSupports_sizes G T hlarge).2
  have hc := buildRuntimeLocalForestPipeline_cost G T hmst hlarge
  change (buildRuntimeLocalForestPipeline G T hmst hlarge).cost ≤ source.cost+6*G.n+
    7*B+(123+64*q)*N+(20*treeQueryOverhead+72+32*q)*C+7*A+2*K+119*(2*N+C)+
    3*(N+A)*ufB1 (N+A)+40*(N+A)+1+1100*treeQueryOverhead*(3*N+A+C+1)+
    1061*N+192*A+192*C+6 at hc
  have hQ : treeQueryOverhead=30 := by norm_num [treeQueryOverhead]
  rw [hQ] at hc
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at hc
  have hc' : (buildRuntimeLocalForestPipeline G T hmst hlarge).cost ≤ source.cost+
    (6*G.n+7*B+(123+64*q)*N+(672+32*q)*C+7*A+2*K+119*(2*N+C)+
    3*(N+A)*ufB1 (N+A)+40*(N+A)+1+33000*(3*N+A+C+1)+1061*N+192*A+192*C+6) := by
    omega
  have hcR : ((buildRuntimeLocalForestPipeline G T hmst hlarge).cost : ℝ)≤(source.cost : ℝ)+
    ((6*G.n+7*B+(123+64*q)*N+(672+32*q)*C+7*A+2*K+119*(2*N+C)+
    3*(N+A)*ufB1 (N+A)+40*(N+A)+1+33000*(3*N+A+C+1)+1061*N+192*A+192*C+6 : ℕ) : ℝ) := by
    exact_mod_cast hc'
  have hw := localGlobalWork_le G.n N B A C K q G.n_pos hN hB hA hC hK
  have hs := buildRuntimeLocalInnerPipeline_cost_le G T hmst hlarge
  change (source.cost : ℝ)≤_ at hs
  dsimp only [q] at hw
  generalize hpCost : (buildRuntimeLocalForestPipeline G T hmst hlarge).cost = pipelineCost at hcR ⊢
  generalize hsCost : source.cost = sourceCost at hs hcR
  nlinarith only [hcR,hw,hs]
end SSSP.Local
