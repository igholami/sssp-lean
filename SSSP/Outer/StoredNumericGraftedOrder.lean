import SSSP.Outer.StoredNumericGraftedForestShape
import SSSP.Outer.StoredNumericInnerForestSemantics
import SSSP.Primitives.ForestExpansionHeightOrder
import SSSP.Primitives.TerminalPrunedNodeWitness
import SSSP.Local.ForestPairHeightOrder

/-! Positive parent heights require no attachment-order hypothesis. Once exact
SCC-pair semantics are known, branching and terminal coverage force monotonicity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

 theorem StoredNumericGlobalClassForest.height_parent (global : StoredNumericGlobalClassForest prelude parts) :
    ∀u p,global.forest.index.forest.parent u=some p→ global.forest.index.height u≤global.forest.index.height p := by
  cases global with
  | mk terminals events forest hf hi hl =>
    subst forest
    exact buildClassedJoinForest_height_parent events

 theorem StoredNumericGlobalClassForest.parent_positive (global : StoredNumericGlobalClassForest prelude parts) :
    ∀u p,global.forest.index.forest.parent u=some p→0<global.forest.index.height p := by
  cases global with
  | mk terminals events forest hf hi hl =>
    subst forest
    exact buildClassedJoinForest_parent_positive events

namespace StoredNumericGraftedForest
variable {global : StoredNumericGlobalClassForest prelude parts} (out : StoredNumericGraftedForest global)

 theorem expansion_parent_positive : ∀u p,out.expansion.forest.parent u=some p→0<out.expansion.height p := by
  rw [out.expansion.forest_eq,out.expansion.height_eq]
  apply buildExpansionHeights_parent_positive
  · exact StoredNumericGraftedForest.owner_roots_injective global out global.leaf_injective
  · intro r q hr
    exact StoredNumericGraftedForest.owner_is_leaf global out global.leaf_is_leaf r q
  · exact global.parent_positive
  · exact out.inner.parent_positive

 theorem parent_positive : ∀u p,out.expansion.result.forest.parent u=some p→0<out.expansion.result.height p := by
  apply out.expansion.result.parent_height_positive
  apply out.expansion.flattened.parent_height_positive
  exact out.expansion_parent_positive

noncomputable def stateLeaf (s : Fin prep.special.size) : Fin out.expansion.result.size :=
  out.expansion.result.terminalLeaf (parts.components.part s)

 theorem height_parent (pair : PairBottleneckSemantics prep.radial.state.graph out.expansion.result.forest
      out.expansion.result.height out.stateLeaf) :
    ∀u p,out.expansion.result.forest.parent u=some p→ out.expansion.result.height u≤out.expansion.result.height p := by
  have cover : ∀q : Fin parts.components.size,∃s,out.stateLeaf s=out.expansion.result.terminalLeaf q := by
    intro q
    exact ⟨parts.components.representative q,by rw [stateLeaf,parts.components.representative_part]⟩
  have free : ∀C,(∀s,out.stateLeaf s≠C)→∀q,out.expansion.result.terminalLeaf q≠C := by
    intro C hn q hq
    obtain ⟨s,hs⟩ := cover q
    exact hn s (hs.trans hq)
  apply pair.height_parent
  · intro s
    exact out.terminal_zero global.leaf_injective _
  · intro s v
    exact out.terminal_leaf global.leaf_injective global.leaf_is_leaf _ v
  · intro C
    obtain ⟨q,hq⟩ := out.terminal_descendant C
    obtain ⟨s,hs⟩ := cover q
    exact ⟨s,hs.symm ▸ hq⟩
  · intro C hn
    exact out.nonterminal_children C (free C hn)
  · intro C hn
    obtain ⟨a,b,hab⟩ := out.expansion.result.nonterminal_lca_witness C (free C hn)
    obtain ⟨s,hs⟩ := cover a
    obtain ⟨t,ht⟩ := cover b
    exact ⟨s,t,by rw [hs,ht];exact hab⟩
  · exact out.parent_positive
end StoredNumericGraftedForest
end SSSP.Outer
