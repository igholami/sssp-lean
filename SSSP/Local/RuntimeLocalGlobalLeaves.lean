import SSSP.Local.RuntimeLocalGlobalExpansion
import SSSP.Primitives.TerminalExpansionLeaves

/-! Physical leaf shape and branching of the final actual local graft. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
-- Lean's optional premise-frequency export traverses these deeply dependent
-- wrapper signatures exponentially. Exclude this namespace from automatic
-- premise retrieval; every declaration is still kernel checked and named.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RuntimeLocalGlobalExpansion"

namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n}
    {inner : RuntimeLocalInnerData p prelude hlarge}
    {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}

namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)

 theorem stored_leaves_injective : Function.Injective out.leaves.val := by
  intro u v he
  apply inner.terminal_injective
  exact (out.leaves.property u).symm.trans (he.trans (out.leaves.property v))

 theorem stored_leaves_is_leaf (s : Fin computed.prepared.packing.arrays.inverse.size) :
    ∀u,inner.joined.expansion.result.forest.parent u≠some (out.leaves.val s) := by
  rw [out.leaves.property s]
  exact inner.terminal_leaf s

 theorem expanded_leaf_injective : Function.Injective out.expansion.leaf :=
  TerminalForestExpansion.leaf_injective (base := global.forest.index.forest) (inner := inner.joined.expansion.result.forest)
    (baseHeight := global.forest.index.height) (innerHeight := inner.joined.expansion.result.height)
    (terminal := out.leaves.val) (label := out.attachment) out.expansion (RuntimeLocalGlobalExpansion.root_owner_injective inner packing global out) out.stored_leaves_injective

 theorem terminal_injective : Function.Injective out.expansion.result.terminalLeaf :=
  TerminalForestExpansion.result_terminal_injective (base := global.forest.index.forest) (inner := inner.joined.expansion.result.forest)
    (baseHeight := global.forest.index.height) (innerHeight := inner.joined.expansion.result.height)
    (terminal := out.leaves.val) (label := out.attachment) out.expansion (RuntimeLocalGlobalExpansion.root_owner_injective inner packing global out) out.stored_leaves_injective

 theorem expanded_leaf_is_leaf (s : Fin computed.prepared.packing.arrays.inverse.size) :
    ∀u,out.expansion.forest.parent u≠some (out.expansion.leaf s) :=
  TerminalForestExpansion.leaf_is_leaf (base := global.forest.index.forest) (inner := inner.joined.expansion.result.forest)
    (baseHeight := global.forest.index.height) (innerHeight := inner.joined.expansion.result.height)
    (terminal := out.leaves.val) (label := out.attachment) out.expansion (RuntimeLocalGlobalExpansion.root_owner_injective inner packing global out)
    (RuntimeLocalGlobalExpansion.attachment_leaf inner packing global out) out.stored_leaves_is_leaf s

 theorem terminal_leaf (s : Fin computed.prepared.packing.arrays.inverse.size) :
    ∀u,out.expansion.result.forest.parent u≠some (out.expansion.result.terminalLeaf s) :=
  TerminalForestExpansion.result_terminal_is_leaf (base := global.forest.index.forest) (inner := inner.joined.expansion.result.forest)
    (baseHeight := global.forest.index.height) (innerHeight := inner.joined.expansion.result.height)
    (terminal := out.leaves.val) (label := out.attachment) out.expansion (RuntimeLocalGlobalExpansion.root_owner_injective inner packing global out)
    (RuntimeLocalGlobalExpansion.attachment_leaf inner packing global out) out.stored_leaves_is_leaf s

 theorem terminal_descendant (u : Fin out.expansion.result.size) :
    ∃v,out.expansion.result.forest.IsAncestor u (out.expansion.result.terminalLeaf v) :=
  out.expansion.result.terminal_descendant u

 theorem nonterminal_children (u : Fin out.expansion.result.size)
    (hn : ∀s,out.expansion.result.terminalLeaf s≠u) :
    2≤(children out.expansion.result.forest u).length :=
  out.expansion.result.nonterminal_children u hn

 theorem size_le : out.expansion.result.size≤2*computed.prepared.packing.arrays.inverse.size :=
  out.expansion.result.size_le

end RuntimeLocalGlobalExpansion
end SSSP.Local
