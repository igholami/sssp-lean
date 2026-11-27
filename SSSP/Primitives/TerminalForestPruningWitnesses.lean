import SSSP.Primitives.TerminalForestPruningProperties
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
open scoped Classical
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  {rawHeight : Fin rawK→ℝ} (data : TerminalPrunedForest F terminal rawHeight)

/-- Every stored node has an actual state terminal below it; unused components
and unused auxiliary leaves have been removed by the bottom-up pruning. -/
theorem terminal_descendant (i : Fin data.size) : ∃s,data.forest.IsAncestor i (data.terminalLeaf s) := by
  by_cases ht : ∃s,data.terminalLeaf s=i
  · obtain ⟨s,hs⟩:=ht
    exact ⟨s,hs.symm ▸ data.forest.isAncestor_refl i⟩
  · have hn : ∀s,data.terminalLeaf s≠i:=by simpa only [not_exists] using ht
    obtain ⟨s,t,hr⟩:=data.packing.nonterminal_witness i hn
    have h:=(data.lca_raw s t).trans hr
    have hlca : data.forest.lca (data.terminalLeaf s) (data.terminalLeaf t)=some i := by
      cases hc : data.forest.lca (data.terminalLeaf s) (data.terminalLeaf t) with
      | none=>simp only [hc,Option.map_none] at h;cases h
      | some j=>
          simp only [hc,Option.map_some,Option.some.injEq] at h
          exact congrArg some (data.embed_injective h)
    exact ⟨s,(data.forest.lca_is_common_ancestor hlca).1⟩

/-- Every terminal below an internal node belongs to one of its stored children. -/
theorem terminal_child (i : Fin data.size) (hn : ∀s,data.terminalLeaf s≠i)
    (s : Fin states) (hs : data.forest.IsAncestor i (data.terminalLeaf s)) :
    ∃c,data.forest.parent c=some i ∧ data.forest.IsAncestor c (data.terminalLeaf s) :=
  descendant_child data.forest i (data.terminalLeaf s) hs (hn s)

end SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
