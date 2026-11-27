import SSSP.Outer.EmbeddedBlockTree
import SSSP.Outer.BlockBottleneckPropagation

/-! Instantiate block sweeps with implemented MST/tree closures. The budget
field is discharged by the operation theorem for those same closures. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : WeightedDigraph} {k : ℕ} (block : Fin G.k → Fin k)
  (cross : Fin k → List (Fin G.k × Fin G.k × ℝ))
  (hcross : ∀B u v w,(u,v,w)∈cross B ↔ block u=B ∧ block v≠B ∧ (v,w)∈G.adj u)
  (trees : ∀B,EmbeddedBlockTree G (fun v => block v=B))

noncomputable def numericBlockBottleneckSystem : BlockBottleneckSystem G where
  numBlocks := k
  blockOf := block
  crossEdges := cross
  cross_mem := hcross
  close := fun B => (trees B).close
  close_mono := fun B => (trees B).close_mono
  close_outside := fun B => (trees B).close_outside
  close_nonneg := fun B => (trees B).close_nonneg
  close_internal := fun B => (trees B).close_internal
  close_lower := fun B seed labels hn hf => (trees B).close_lower seed labels hn hf
  closeBudget := fun B => 106*(trees B).graph.n+4
  close_cost := fun B => (trees B).close_cost

end SSSP.Outer
