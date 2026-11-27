import SSSP.Local.RuntimeTreeBlockStoredGraph
import SSSP.Primitives.DependentTable

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (data : RuntimeMemberData partition.stateBlock)
  (arcs : List (StoredArcRecord P)) (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind)

noncomputable def buildRuntimeStoredBlockGraphTable :
    Comp (∀B,RuntimeStoredBlockGraph P index partition data arcs B) :=
  let buckets := buildRuntimeInternalBuckets P index partition.stateBlock arcs
  Comp.bind (⟨⟨buckets.val,rfl⟩,buckets.trace⟩ :
    Comp {returned : Fin partition.size → List (Fin n × Fin n × ℝ) // returned=buckets.val}) fun returned =>
      buildDependentTable (fun B => buildRuntimeStoredBlockGraph P index partition data arcs ha
        returned.val (fun B => congrFun returned.property B) B)

theorem buildRuntimeStoredBlockGraph_cost
    (buckets : Fin partition.size → List (Fin n × Fin n × ℝ))
    (hbuckets : ∀B,buckets B=(buildRuntimeInternalBuckets P index partition.stateBlock arcs).val B)
    (B : Fin partition.size) :
    (buildRuntimeStoredBlockGraph P index partition data arcs ha buckets hbuckets B).cost ≤
      1+(data.members B).size+16*(buckets B).length := by
  have he := buildRuntimeLocalEdgeArray_cost partition.stateBlock data B (buckets B) (by
    intro r hr
    exact runtimeInternalBucket_valid P index partition arcs ha B r ((hbuckets B) ▸ hr))
  have hv := congrArg List.length (buildRuntimeLocalEdgeArray_values partition.stateBlock data B (buckets B) (by
    intro r hr
    exact runtimeInternalBucket_valid P index partition arcs ha B r ((hbuckets B) ▸ hr)))
  simp only [List.length_map,Array.length_toList] at hv
  have hg := buildStoredRuntimeBlockGraph_cost (buildRuntimeLocalEdgeArray partition.stateBlock data B (buckets B) (by
    intro r hr
    exact runtimeInternalBucket_valid P index partition arcs ha B r ((hbuckets B) ▸ hr))).val
  unfold buildRuntimeStoredBlockGraph
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_singleton]
  change 1+(buildRuntimeLocalEdgeArray partition.stateBlock data B (buckets B) _).cost+
    (buildStoredRuntimeBlockGraph (buildRuntimeLocalEdgeArray partition.stateBlock data B (buckets B) _).val).cost ≤ _
  omega

theorem buildRuntimeStoredBlockGraphTable_cost :
    (buildRuntimeStoredBlockGraphTable P index partition data arcs ha).cost ≤
      n+4*partition.size+27*arcs.length := by
  let buckets := (buildRuntimeInternalBuckets P index partition.stateBlock arcs).val
  let make := fun B => buildRuntimeStoredBlockGraph P index partition data arcs ha buckets (fun _ => rfl) B
  have hcost := buildRuntimeInternalBuckets_cost P index partition.stateBlock arcs
  have hlen := buildRuntimeInternalBuckets_total_length P index partition.stateBlock arcs
  have hm := data.total_size
  rw [← List.ofFn_eq_map,List.sum_ofFn] at hm hlen
  have hs : ((List.finRange partition.size).map (fun B => (make B).cost)).sum ≤
      partition.size+n+16*arcs.length := by
    rw [← List.ofFn_eq_map,List.sum_ofFn]
    calc
      _ ≤ ∑B : Fin partition.size, (1+(data.members B).size+16*(buckets B).length) := by
        apply Finset.sum_le_sum
        intro B _
        exact buildRuntimeStoredBlockGraph_cost P index partition data arcs ha buckets (fun _ => rfl) B
      _ = partition.size+n+16*(∑B : Fin partition.size,(buckets B).length) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          smul_eq_mul,Nat.mul_one,← Finset.mul_sum]
        rw [hm]
      _ ≤ partition.size+n+16*arcs.length := by dsimp only [buckets];omega
  unfold buildRuntimeStoredBlockGraphTable
  simp only [Comp.bind_cost',buildDependentTable_cost]
  change (buildRuntimeInternalBuckets P index partition.stateBlock arcs).cost+
    (2*partition.size+((List.finRange partition.size).map (fun B => (make B).cost)).sum) ≤ _
  omega

end SSSP.Local
