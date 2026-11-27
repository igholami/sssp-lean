import SSSP.Outer.StoredNumericGraftedForest
import SSSP.Outer.StoredNumericInnerForestSemantics
import SSSP.Primitives.ForestExpansionHeightOrder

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
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  {global : StoredNumericGlobalClassForest prelude parts}

namespace StoredNumericGraftedForest
variable (out : StoredNumericGraftedForest global)

theorem inner_terminal_injective : Function.Injective out.inner.result.terminalLeaf := by
  apply out.inner.result.terminalLeaf_injective
  exact enumeratedKruskalLeaf_injective out.inner.source.records

theorem inner_terminal_leaf (s : Fin parts.components.size) :
    ∀u,out.inner.result.forest.parent u≠some (out.inner.result.terminalLeaf s) := by
  apply out.inner.result.terminal_is_leaf
  apply out.inner.flattened.terminal_leaf_preserved
  exact out.inner.source.raw.leaf_is_leaf

theorem terminal_injective (hinj : Function.Injective global.forest.index.leaf) :
    Function.Injective out.expansion.result.terminalLeaf :=
  out.expansion.result_terminal_injective (StoredNumericGraftedForest.owner_roots_injective global out hinj) out.inner_terminal_injective

theorem terminal_leaf (hinj : Function.Injective global.forest.index.leaf)
    (hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t))
    (s : Fin parts.components.size) :
    ∀u,out.expansion.result.forest.parent u≠some (out.expansion.result.terminalLeaf s) :=
  out.expansion.result_terminal_is_leaf (StoredNumericGraftedForest.owner_roots_injective global out hinj)
    (StoredNumericGraftedForest.owner_is_leaf global out hleaf) out.inner_terminal_leaf s

theorem terminal_zero (hinj : Function.Injective global.forest.index.leaf) (s : Fin parts.components.size) :
    out.expansion.result.height (out.expansion.result.terminalLeaf s)=0 := by
  rw [out.expansion.result.height_eq]
  change out.expansion.height (out.expansion.result.embed (out.expansion.result.terminalLeaf s))=0
  rw [out.expansion.result.embed_terminalLeaf]
  rw [out.expansion.height_eq,out.expansion.leaf_eq,
    buildExpansionHeights_local _ _ _ (StoredNumericGraftedForest.owner_roots_injective global out hinj)]
  exact out.inner.leaf_zero s

theorem terminal_descendant (u : Fin out.expansion.result.size) :
    ∃s,out.expansion.result.forest.IsAncestor u (out.expansion.result.terminalLeaf s) :=
  out.expansion.result.terminal_descendant u

theorem nonterminal_children (u : Fin out.expansion.result.size)
    (hn : ∀s,out.expansion.result.terminalLeaf s≠u) :
    2≤(children out.expansion.result.forest u).length :=
  out.expansion.result.nonterminal_children u hn

theorem size_le : out.expansion.result.size≤2*parts.components.size := out.expansion.result.size_le
end StoredNumericGraftedForest
end SSSP.Outer
