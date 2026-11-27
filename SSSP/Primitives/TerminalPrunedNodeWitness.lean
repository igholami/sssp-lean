import SSSP.Primitives.TerminalForestPruningWitnesses
import SSSP.Primitives.TerminalPrunedBottleneck

/-! Every retained nonterminal height is an actual terminal-pair bottleneck. -/
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
open scoped Classical
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  {rawHeight : Fin rawK→ℝ} (data : TerminalPrunedForest F terminal rawHeight)

 theorem nonterminal_lca_witness (i : Fin data.size) (hn : ∀s,data.terminalLeaf s≠i) :
    ∃s t,data.forest.lca (data.terminalLeaf s) (data.terminalLeaf t)=some i := by
  obtain ⟨s,t,hr⟩ := data.packing.nonterminal_witness i hn
  have h := (data.lca_raw s t).trans hr
  refine ⟨s,t,?_⟩
  cases hc : data.forest.lca (data.terminalLeaf s) (data.terminalLeaf t) with
  | none => simp only [hc,Option.map_none] at h;cases h
  | some j =>
    simp only [hc,Option.map_some,Option.some.injEq] at h
    exact congrArg some (data.embed_injective h)

 theorem nonterminal_bottleneck_witness (i : Fin data.size) (hn : ∀s,data.terminalLeaf s≠i) :
    ∃s t,data.forest.IsAncestor i (data.terminalLeaf s) ∧
      data.forest.IsAncestor i (data.terminalLeaf t) ∧
      forestBottleneckValue data.forest data.height data.terminalLeaf s t=(data.height i : WithTop ℝ) := by
  obtain ⟨s,t,h⟩ := data.nonterminal_lca_witness i hn
  exact ⟨s,t,(data.forest.lca_is_common_ancestor h).1,
    (data.forest.lca_is_common_ancestor h).2,by simp only [forestBottleneckValue,h,Option.map_some]⟩

 theorem height_le_of_terminal_bottlenecks (i : Fin data.size) (W : ℝ)
    (terminal_bound : ∀s,data.height (data.terminalLeaf s)≤W)
    (pair_bound : ∀s t,data.forest.IsAncestor i (data.terminalLeaf s) →
      data.forest.IsAncestor i (data.terminalLeaf t) →
      forestBottleneckValue data.forest data.height data.terminalLeaf s t≤(W : WithTop ℝ)) :
    data.height i≤W := by
  by_cases ht : ∃s,data.terminalLeaf s=i
  · obtain ⟨s,rfl⟩ := ht
    exact terminal_bound s
  · obtain ⟨s,t,hs,ht,he⟩ := data.nonterminal_bottleneck_witness i (by simpa only [not_exists] using ht)
    have h := pair_bound s t hs ht
    rw [he] at h
    exact_mod_cast h

end SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
