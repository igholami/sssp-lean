import SSSP.Outer.OuterGraftedHeightOrder
import SSSP.Outer.OuterInnerNodeWitness
import SSSP.Primitives.TerminalExpansionLeaves

/-! Leaf injection, branching and terminal coverage of the actual outer graft. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  {global : OuterGlobalClassForest p index parts}
namespace OuterGraftedForest
variable (out : OuterGraftedForest global)

theorem inner_terminal_injective : Function.Injective out.inner.result.terminalLeaf := by
  apply out.inner.result.terminalLeaf_injective
  rw [out.inner_eq,buildOuterPrunedInnerForest_source global.terminals]
  exact buildOuterInnerForest_leaf_injective global.terminals

theorem inner_terminal_leaf (s : Fin parts.size) :
    ∀u,out.inner.result.forest.parent u≠some (out.inner.result.terminalLeaf s) := by
  apply out.inner.result.terminal_is_leaf
  apply out.inner.flattened.terminal_leaf_preserved
  rw [out.inner_eq,buildOuterPrunedInnerForest_source global.terminals]
  exact buildOuterInnerForest_leaf_is_leaf global.terminals

theorem terminal_injective (hinj : Function.Injective global.forest.index.leaf) :
    Function.Injective out.expansion.result.terminalLeaf :=
  out.expansion.result_terminal_injective (OuterGraftedForest.owner_roots_injective global out hinj) out.inner_terminal_injective

theorem terminal_leaf (hinj : Function.Injective global.forest.index.leaf)
    (hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t))
    (s : Fin parts.size) :
    ∀u,out.expansion.result.forest.parent u≠some (out.expansion.result.terminalLeaf s) :=
  out.expansion.result_terminal_is_leaf (OuterGraftedForest.owner_roots_injective global out hinj)
    (OuterGraftedForest.owner_is_leaf global out hleaf) out.inner_terminal_leaf s

theorem terminal_zero (hinj : Function.Injective global.forest.index.leaf) (s : Fin parts.size) :
    out.expansion.result.height (out.expansion.result.terminalLeaf s)=0 := by
  rw [out.expansion.result.height_eq]
  change out.expansion.height (out.expansion.result.embed (out.expansion.result.terminalLeaf s))=0
  rw [out.expansion.result.embed_terminalLeaf]
  exact out.expansion_leaf_zero hinj s

theorem terminal_descendant (u : Fin out.expansion.result.size) :
    ∃s,out.expansion.result.forest.IsAncestor u (out.expansion.result.terminalLeaf s) :=
  out.expansion.result.terminal_descendant u

theorem nonterminal_children (u : Fin out.expansion.result.size)
    (hn : ∀s,out.expansion.result.terminalLeaf s≠u) :
    2≤(children out.expansion.result.forest u).length :=
  out.expansion.result.nonterminal_children u hn

theorem size_le : out.expansion.result.size≤2*parts.size := out.expansion.result.size_le
end OuterGraftedForest
end SSSP.Outer
