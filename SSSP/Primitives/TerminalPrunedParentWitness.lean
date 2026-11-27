import SSSP.Primitives.TerminalPrunedNodeWitness
import SSSP.Primitives.TerminalParentLCA

/-! Every parent of a retained terminal is its LCA with another retained
terminal. Unused raw allocation slots have already been removed. -/
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  {height : Fin rawK→ℝ} (data : TerminalPrunedForest F terminal height)

theorem leaf_parent_witness (injective : Function.Injective data.terminalLeaf)
    (terminal_leaf : ∀s q,data.forest.parent q≠some (data.terminalLeaf s))
    (u : Fin states) (p : Fin data.size) (hp : data.forest.parent (data.terminalLeaf u)=some p) :
    ∃v : Fin states,u≠v ∧ data.forest.lca (data.terminalLeaf u) (data.terminalLeaf v)=some p := by
  have hnonterminal : ∀s,data.terminalLeaf s≠p := by
    intro s he
    exact terminal_leaf s (data.terminalLeaf u) (hp.trans (congrArg some he.symm))
  obtain ⟨a,b,hab⟩ := data.nonterminal_lca_witness p hnonterminal
  have hne : a≠b := by
    intro he
    subst b
    rw [data.forest.lca_self] at hab
    exact hnonterminal a (Option.some.inj hab)
  have ha := data.forest.lca_is_common_ancestor hab
  by_cases hu : u=a
  · refine ⟨b,by rw [hu];exact hne,?_⟩
    exact leaf_parent_lca data.forest hp (terminal_leaf u) (fun h => hne (hu.symm.trans (injective h))) ha.2
  · exact ⟨a,hu,leaf_parent_lca data.forest hp (terminal_leaf u) (fun h => hu (injective h)) ha.1⟩

end SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
