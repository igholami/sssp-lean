import SSSP.Local.StoredLocalTypeIPrelude
import SSSP.Local.RuntimeMiddleJoinStreamCost

/-! Sum the costs of the actual cutoff, component and separate-grid caches.
Disjoint packed blocks supply the aggregate component bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

 theorem runtimeBlockGraph_size_le (B : Fin computed.prepared.partition.size) :
    (computed.trees B).block.graph.n ≤ computed.prepared.packing.arrays.inverse.size := by
  calc
    _ ≤ ∑C : Fin computed.prepared.partition.size,(computed.trees C).block.graph.n :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
    _ = _ := runtimeBlockGraph_sizes_sum (computed := computed)

 theorem buildRuntimeSubthresholdTable_cost
    (cutoff : Fin computed.prepared.partition.size → ℝ) :
    ((buildDependentTable (fun B =>buildStoredSubthresholdComponents (computed.trees B).block.graph
      (computed.trees B).selected (cutoff B))).cost : ℝ) ≤
      2*(computed.prepared.partition.size : ℝ)+125*((computed.prepared.packing.arrays.inverse.size : ℝ)+
        (computed.prepared.packing.arrays.inverse.size : ℝ)*tau computed.prepared.packing.arrays.inverse.size) := by
  have hc : ∀B : Fin computed.prepared.partition.size,
      ((buildStoredSubthresholdComponents (computed.trees B).block.graph (computed.trees B).selected (cutoff B)).cost : ℝ) ≤
        125*((((computed.trees B).selected.length : ℕ) : ℝ)+
          ((computed.trees B).block.graph.n : ℝ)*tau computed.prepared.packing.arrays.inverse.size) := by
    intro B
    have hn : 1≤(computed.trees B).block.graph.n := by have hh := (computed.trees B).block.root.isLt;omega
    have h := buildStoredSubthresholdComponents_cost (computed.trees B).block.graph hn (computed.trees B).selected (cutoff B)
    exact h.trans (by gcongr;exact tau_mono (runtimeBlockGraph_size_le B))
  have hs := Finset.sum_le_sum (fun B (_ : B∈(Finset.univ : Finset (Fin computed.prepared.partition.size))) =>hc B)
  have hl := runtimeSelectedBlock_length_sum_le (computed := computed)
  rw [←List.ofFn_eq_map,List.sum_ofFn] at hl
  have hsz := runtimeBlockGraph_sizes_sum (computed := computed)
  have hlR : (∑B : Fin computed.prepared.partition.size,((computed.trees B).selected.length : ℝ)) ≤
      (computed.prepared.packing.arrays.inverse.size : ℝ) := by exact_mod_cast hl
  have hszR : (∑B : Fin computed.prepared.partition.size,((computed.trees B).block.graph.n : ℝ))=
      (computed.prepared.packing.arrays.inverse.size : ℝ) := by exact_mod_cast hsz
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,hszR] at hs
  rw [buildDependentTable_cost,←List.ofFn_eq_map,List.sum_ofFn]
  push_cast
  nlinarith only [hs,hlR]

 theorem buildStoredLocalTypeIData_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    ((buildStoredLocalTypeIData p hmst hlarge).cost : ℝ) ≤
      (p.index.size : ℝ)+
      ((181+32*(Nat.clog 2 (26*L G.n+2)+1)+64*runtimeSeparateSteps G T data : ℕ) : ℝ)*
        (computed.prepared.partition.size : ℝ)+
      125*((computed.prepared.packing.arrays.inverse.size : ℝ)+
        (computed.prepared.packing.arrays.inverse.size : ℝ)*tau computed.prepared.packing.arrays.inverse.size) := by
  let cutoffs := buildStoredLocalCutoffs p hmst hlarge
  have hc : (cutoffs.cost : ℝ)≤(p.index.size : ℝ)+
      ((47+32*(Nat.clog 2 (26*L G.n+2)+1) : ℕ) : ℝ)*(computed.prepared.partition.size : ℝ) := by
    exact_mod_cast buildStoredLocalCutoffs_cost p hmst hlarge
  have ht := buildRuntimeSubthresholdTable_cost (computed := computed) (fun B =>(cutoffs.val.2 B).value)
  have hg : ((buildRuntimeSeparateGrids p cutoffs.val.1 cutoffs.val.2).cost : ℝ)≤
      ((132+64*runtimeSeparateSteps G T data : ℕ) : ℝ)*(computed.prepared.partition.size : ℝ) := by
    exact_mod_cast buildRuntimeSeparateGrids_cost p cutoffs.val.1 cutoffs.val.2
  unfold buildStoredLocalTypeIData
  simp only [Comp.bind_cost',Comp.pure_cost,add_zero,Nat.cast_add,←add_assoc]
  change (cutoffs.cost : ℝ)+_+_ ≤ _
  push_cast at hc hg ⊢
  nlinarith only [hc,ht,hg]
end SSSP.Local
