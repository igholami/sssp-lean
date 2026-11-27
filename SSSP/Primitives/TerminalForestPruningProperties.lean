import SSSP.Primitives.TerminalForestPruningConstruction
import SSSP.Primitives.TerminalForestPruningBranching
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open scoped Classical

/-- A forest whose nonterminals branch has at most twice as many vertices as
terminal IDs. The bound also covers disconnected and empty forests. -/
theorem branching_forest_size {n states : ℕ} (F : RootedForest n)
    (terminal : Fin states→Fin n)
    (hbranch : ∀v,(∀s,terminal s≠v)→2≤(children F v).length) : n≤2*states := by
  let leaves : Finset (Fin n):=Finset.univ.image terminal
  let internal : Finset (Fin n):=Finset.univ \ leaves
  have hleaves : leaves.card≤states := by
    exact (Finset.card_image_le).trans (by simp)
  have hsplit : leaves.card+internal.card=n := by
    have h:=Finset.card_sdiff_add_card_eq_card (show leaves⊆Finset.univ from Finset.subset_univ _)
    simpa only [internal,Finset.card_univ,Fintype.card_fin,Nat.add_comm] using h
  have hcount : 2*internal.card≤∑v∈internal,(children F v).length := by
    calc
      2*internal.card=∑_v∈internal,2 := by simp [Nat.mul_comm]
      _≤∑v∈internal,(children F v).length := by
        apply Finset.sum_le_sum
        intro v hv
        apply hbranch v
        intro s hs
        have hv':v∉leaves:=(Finset.mem_sdiff.mp hv).2
        apply hv'
        exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩
  have hall : (∑v : Fin n,(children F v).length)≤n := by
    have h:=(SSSP.External.buildStaticTreeInput F).val.children_size
    change (∑v,((buildOrderedTreeInput F).val.childArray v).length)≤n at h
    simpa only [(buildOrderedTreeInput F).val.childArray_eq] using h
  have hsub : (∑v∈internal,(children F v).length)≤∑v : Fin n,(children F v).length :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

namespace TerminalPrunedForest
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  {rawHeight : Fin rawK→ℝ} (data : TerminalPrunedForest F terminal rawHeight)

theorem terminal_is_leaf (hleaf : ∀s c,F.parent c≠some (terminal s)) (s : Fin states) :
    ∀j,data.forest.parent j≠some (data.terminalLeaf s) := by
  intro j hp
  have h:=data.parent_embed j
  rw [hp,Option.map_some,data.packing.embed_terminalLeaf] at h
  exact data.rewired.leaf_preserved (terminal s) (hleaf s) (data.embed j) h.symm

theorem nonterminal_children (i : Fin data.size) (hnative : ∀s,data.terminalLeaf s≠i) :
    2≤(children data.forest i).length := by
  obtain ⟨s,t,hl⟩:=data.packing.nonterminal_witness i hnative
  have h:= (data.lca_raw s t).trans hl
  have hlca : data.forest.lca (data.terminalLeaf s) (data.terminalLeaf t)=some i := by
    cases hc : data.forest.lca (data.terminalLeaf s) (data.terminalLeaf t) with
    | none=>simp only [hc,Option.map_none] at h; cases h
    | some j=>
        simp only [hc,Option.map_some,Option.some.injEq] at h
        exact congrArg some (data.embed_injective h)
  exact lca_children_count data.forest _ _ i hlca (hnative s) (hnative t)

theorem size_le : data.size≤2*states :=
  branching_forest_size data.forest data.terminalLeaf data.nonterminal_children

end TerminalPrunedForest
end SSSP.Primitives.TerminalForestPruning
