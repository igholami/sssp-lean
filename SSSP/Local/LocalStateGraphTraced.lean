import SSSP.Local.StoredLocalRadialCost
import SSSP.Local.RuntimeRadialPreparationCost
import SSSP.Local.RuntimeStateGraphSize
import SSSP.Local.ThresholdComponents

/-!
# Traced Local Radial State Graph (Lemma 5.7 construction)

`buildLocalStateGraph` runs the stored radial pipeline on the computed owner data: compressed
pivot bottlenecks, macro flags, near forest, shell grids and native classifications
(`buildOwnerStoredRadialTables`), dense state packing, physical images, arc enumeration and
block partition (`prepareRuntimeRadialGraph`), and the stored runtime state graph
(`buildRuntimeStateGraph`). Its value is the radial parameter record of those owners; the
recorded work is that of the constructed arrays.
-/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-- Constructive build of the local radial state graph from computed owner data. -/
noncomputable def buildLocalStateGraph
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀ v, data.assignment.owner v = data.decomp.owner v)
    (hpivots : ∀ v, v ∈ data.pivotVertices ↔
      v ∈ pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    Comp (RadialParams (reducedGraph G T)) :=
  Comp.bind (buildOwnerStoredRadialTables data howner hpivots) fun tables =>
    Comp.bind (prepareRuntimeRadialGraph (localRadialParams G T data.decomp) tables) fun prepared =>
      Comp.bind (buildRuntimeStateGraph (localRadialParams G T data.decomp) prepared) fun _ =>
        Comp.pure (localRadialParams G T data.decomp)

theorem buildLocalStateGraph_val
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀ v, data.assignment.owner v = data.decomp.owner v)
    (hpivots : ∀ v, v ∈ data.pivotVertices ↔
      v ∈ pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (buildLocalStateGraph G T data howner hpivots).val = localRadialParams G T data.decomp := rfl

/-- Recorded work of the traced local state graph: `O(m + N * (1 + log K + τ(N)))`. -/
theorem buildLocalStateGraph_cost_le (hN : 2 * (L G.n) ^ 4 < G.n)
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀ v, data.assignment.owner v = data.decomp.owner v)
    (hpivots : ∀ v, v ∈ data.pivotVertices ↔
      v ∈ pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    ((buildLocalStateGraph G T data howner hpivots).cost : ℝ) ≤
      12500 * (G.m : ℝ) + (40 * (localLogK (localB G.n) : ℝ) + 100700) * (G.n : ℝ) +
        1000 * (G.n : ℝ) * tau G.n + 10 := by
  let P := localRadialParams G T data.decomp
  let tables := buildOwnerStoredRadialTables data howner hpivots
  have h1 := buildOwnerStoredRadialTables_cost data howner hpivots hN
  change (tables.cost : ℝ) ≤ _ at h1
  have h2 := prepareRuntimeRadialGraph_cost P tables.val
  have h3 : ((buildRuntimeStateGraph P (prepareRuntimeRadialGraph P tables.val).val).cost : ℝ) ≤
      152 * ((reducedGraph G T).m : ℝ) + 42 * ((reducedGraph G T).n : ℝ) := by
    exact_mod_cast buildRuntimeStateGraph_cost_linear P tables.val
  have hm : (reducedGraph G T).m ≤ G.m := by
    rw [reducedGraph_m]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := G.m))
  have hmR : ((reducedGraph G T).m : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast hm
  have hnR : ((reducedGraph G T).n : ℝ) = (G.n : ℝ) := rfl
  have h4 : tau (4 * G.n) ≤ 2 * tau G.n := tau_four_mul_le G.n
  have hn0 : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have h4n : (G.n : ℝ) * tau (4 * G.n) ≤ (G.n : ℝ) * (2 * tau G.n) :=
    mul_le_mul_of_nonneg_left h4 hn0
  have hκ : (treeQueryOverhead : ℝ) = 30 := by norm_num [treeQueryOverhead]
  have hcost : (buildLocalStateGraph G T data howner hpivots).cost =
      tables.cost + (prepareRuntimeRadialGraph P tables.val).cost +
        (buildRuntimeStateGraph P (prepareRuntimeRadialGraph P tables.val).val).cost := by
    simp only [buildLocalStateGraph, Comp.bind_cost', Comp.pure_cost, add_zero]
    exact (Nat.add_assoc _ _ _).symm
  rw [hcost]
  push_cast
  rw [hκ] at h1
  rw [hnR] at h3
  change _ ≤ 11484 * ((reducedGraph G T).m : ℝ) + 439 * (G.n : ℝ) + 440 * (G.n : ℝ) * tau (4 * G.n) at h2
  have hτ0 : 0 ≤ tau G.n := by
    exact le_of_lt (tau_pos G.n)
  nlinarith [h4n, hmR, h1, h2, h3]

end SSSP.Local
