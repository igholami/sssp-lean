import SSSP.Outer.StoredZeroContractionCorrectness

/-! Actual zero-component contraction, retaining the partition, original edge
records, and constructed incidence arrays. Component labels come from the
checked shared traversal and keyed word-minimum construction. The earlier
quasilinear bound below remains a compatible interface. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives

structure StoredZeroContractionResult (G : Multigraph) (s : Fin G.n) where
  partition : StoredZeroPartition G s
  data : StoredZeroGraphData G partition

def StoredZeroContractionResult.contracted {G : Multigraph} {s : Fin G.n}
    (result : StoredZeroContractionResult G s) : ZeroContracted G s where
  Gc := result.data.posGraph
  sc := result.partition.source
  n_le := result.partition.size_le
  m_le := result.data.size_le
  compOf := result.partition.projection
  repOf := result.partition.representative
  compOf_s := result.partition.source_eq
  compOf_repOf := result.partition.representative_eq
  compOf_isSome_iff := result.partition.present_iff
  compOf_eq_iff := result.partition.same_iff
  dist_eq := storedZeroGraph_dist_eq result.partition result.data

/-- Retain the original edge-ID array as well as the public contracted graph. -/
noncomputable def buildStoredZeroContractionResult (G : Multigraph) (s : Fin G.n) :
    Comp (StoredZeroContractionResult G s) :=
  let partition := buildStoredZeroPartition G s
  let graph := buildStoredZeroGraphData G partition.val
  {val := ⟨partition.val,graph.val⟩,trace := partition.trace++graph.trace}

noncomputable def buildStoredZeroContraction (G : Multigraph) (s : Fin G.n) : Comp (ZeroContracted G s) :=
  let result := buildStoredZeroContractionResult G s
  {val := result.val.contracted,trace := result.trace}

theorem buildStoredZeroContractionResult_cost (G : Multigraph) (s : Fin G.n) :
    ((buildStoredZeroContractionResult G s).cost : ℝ)≤
      200*(G.m : ℝ)+200*(G.n : ℝ)*tau G.n+10 := by
  let partition := buildStoredZeroPartition G s
  let graph := buildStoredZeroGraphData G partition.val
  have hp := buildStoredZeroPartition_cost G s
  have hg := buildStoredZeroGraphData_cost G partition.val
  change (partition.cost : ℝ)≤23*(G.n : ℝ)+134*(G.m : ℝ)+120*(G.n : ℝ)*tau G.n+3 at hp
  have hg' : (graph.cost : ℝ)≤(partition.val.size : ℝ)+23*(G.m : ℝ) := by exact_mod_cast hg
  have hn : (partition.val.size : ℝ)≤(G.n : ℝ) := by exact_mod_cast partition.val.size_le
  have hm : 0≤(G.m : ℝ) := Nat.cast_nonneg _
  have ht := mul_le_mul_of_nonneg_left (tau_ge_two G.n) (Nat.cast_nonneg G.n : (0 : ℝ)≤G.n)
  unfold buildStoredZeroContractionResult
  simp only [Comp.cost,List.length_append,Nat.cast_add]
  change (partition.cost : ℝ)+(graph.cost : ℝ)≤_
  nlinarith only [hp,hg',hn,hm,ht]

theorem buildStoredZeroContraction_cost (G : Multigraph) (s : Fin G.n) :
    ((buildStoredZeroContraction G s).cost : ℝ)≤
      200*(G.m : ℝ)+200*(G.n : ℝ)*tau G.n+10 :=
  buildStoredZeroContractionResult_cost G s

end SSSP.Outer
