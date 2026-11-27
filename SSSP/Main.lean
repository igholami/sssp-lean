import SSSP.Outer.FinalCorrectness

/-!
Theorem 1 of *Linear Single-Source Shortest Path, Almost*.

`Multigraph` is an adjacency-list undirected multigraph with finite nonnegative
real edge lengths. A run contains an output (distances and predecessor edges)
and a finite trace of unit-cost comparison--addition/word operations.

The statement below spells out termination, exact distances, the shortest-path
tree, and expected running time. The regularization `n + 16` makes the triple
logarithm meaningful on every input; it is the paper's Section 2 convention.
The constant is absolute: neither the graph nor its edge lengths determine it.

The statement names the assembled implementation `Outer.shortestPaths` directly.
Its two attributed external
algorithm contracts are the indexed Fibonacci heap and initializable array
listed in `scripts/external_axioms.json`.
-/

set_option autoImplicit false

namespace SSSP
open Model

/-- The implemented `Outer.shortestPaths` algorithm terminates almost surely, returns exact source
 distances and a shortest-path tree on every supported run, and uses expected
 `O(m + n log log log n)` unit-cost operations. -/
theorem main :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (graph : Multigraph) (source : Fin graph.n),
      -- Total probability one on finite terminating runs.
      (∑' run, Outer.shortestPaths graph source run) = 1 ∧
      -- Every supported output gives exact distances and a shortest-path tree.
      (∀ run ∈ (Outer.shortestPaths graph source).support,
        (∀ vertex, run.val.distOut vertex = graph.dist source vertex) ∧
        graph.IsShortestPathTree source run.val.parent) ∧
      -- Expected number of primitive operations, including additions/comparisons.
      (∑' run, Outer.shortestPaths graph source run * (run.trace.length : ENNReal)) ≤
        ENNReal.ofReal (C * ((graph.m : ℝ) + (graph.n : ℝ) *
          (1 + Real.logb 2 (Real.logb 2 (Real.logb 2 ((graph.n : ℝ) + 16)))))) := by
  obtain ⟨C, hC, specification⟩ := paper_main
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro graph source
  refine ⟨Outer.shortestPaths_terminating_mass graph source,
    (specification graph source).1, ?_⟩
  have hwork : ENNReal.ofReal ((graph.m : ℝ) + (graph.n : ℝ) * tau graph.n) =
      (graph.m : ENNReal) + (graph.n : ENNReal) * ENNReal.ofReal (tau graph.n) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (tau_pos graph.n).le),
      ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have bound := (specification graph source).2
  change LVComp.expectedCost (Outer.shortestPaths graph source) ≤
    ENNReal.ofReal (C.toReal * ((graph.m : ℝ) + (graph.n : ℝ) * tau graph.n))
  simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hC, hwork] using bound

end SSSP
