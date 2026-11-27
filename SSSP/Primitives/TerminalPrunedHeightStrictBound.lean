import SSSP.Primitives.TerminalPrunedNodeWitness

/-! Strict node-height bounds from actual terminal bottleneck witnesses. -/
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
open scoped Classical
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
    {rawHeight : Fin rawK→ℝ} (data : TerminalPrunedForest F terminal rawHeight)

 theorem height_lt_of_terminal_bottlenecks (i : Fin data.size) (W : ℝ)
    (terminal_bound : ∀s,data.height (data.terminalLeaf s)<W)
    (pair_bound : ∀s t,data.forest.IsAncestor i (data.terminalLeaf s) →
      data.forest.IsAncestor i (data.terminalLeaf t) →
      forestBottleneckValue data.forest data.height data.terminalLeaf s t<(W : WithTop ℝ)) :
    data.height i<W := by
  by_cases ht : ∃s,data.terminalLeaf s=i
  · obtain ⟨s,rfl⟩ := ht
    exact terminal_bound s
  · obtain ⟨s,t,hs,ht,he⟩ := data.nonterminal_bottleneck_witness i (by simpa only [not_exists] using ht)
    have h := pair_bound s t hs ht
    rw [he] at h
    exact WithTop.coe_lt_coe.mp h

end SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
