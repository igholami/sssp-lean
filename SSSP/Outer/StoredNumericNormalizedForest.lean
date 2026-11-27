import SSSP.Outer.StoredNumericGraftedOrder
import SSSP.Local.ForestPairQueryTransfer

/-! Normalize the already pruned numeric graft once more. Exact terminal
queries survive both passes; SCC-pair correctness proves their input order,
so the returned physical forest has strict heights on every parent edge. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

-- Skip optional editor premise indexing for these deeply indexed declarations.
-- Elaboration and kernel checking remain enabled.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "StoredNumericNormalizedForest"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "normalizeStoredNumericGraft"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredNumericNormalizedForest"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "normalizeStoredNumericGraft_cost"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredNumericNormalizedForest_cost"
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  (global : StoredNumericGlobalClassForest prelude parts)

structure StoredNumericNormalizedForest where
  source : StoredNumericGraftedForest global
  flattened : HeightFlattenedForest source.expansion.result.forest source.expansion.result.terminalLeaf source.expansion.result.height
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest
    source.expansion.result.terminalLeaf source.expansion.result.height

noncomputable def normalizeStoredNumericGraft (source : StoredNumericGraftedForest global) :
    Comp (StoredNumericNormalizedForest global) :=
  Comp.bind (flattenForestHeights source.expansion.result.forest source.expansion.result.terminalLeaf source.expansion.result.height) fun flat =>
  Comp.bind (TerminalForestPruning.buildTerminalPrunedForest flat.rewired.forest
    source.expansion.result.terminalLeaf source.expansion.result.height) fun result =>Comp.pure ⟨source,flat,result⟩

noncomputable def buildStoredNumericNormalizedForest : Comp (StoredNumericNormalizedForest global) :=
  Comp.bind (buildStoredNumericGraftedForest global) (normalizeStoredNumericGraft global)

 theorem normalizeStoredNumericGraft_cost (source : StoredNumericGraftedForest global) :
    (normalizeStoredNumericGraft global source).cost≤338*parts.components.size+5 := by
  have hf := flattenForestHeights_cost source.expansion.result.forest source.expansion.result.terminalLeaf source.expansion.result.height
  have hp := TerminalForestPruning.buildTerminalPrunedForest_cost
    (flattenForestHeights source.expansion.result.forest source.expansion.result.terminalLeaf source.expansion.result.height).val.rewired.forest
    source.expansion.result.terminalLeaf source.expansion.result.height
  have hs := source.size_le
  change source.expansion.result.packing.size≤2*parts.components.size at hs
  simp only [normalizeStoredNumericGraft,Comp.bind_cost',Comp.pure_cost]
  omega

 theorem buildStoredNumericNormalizedForest_cost :
    (buildStoredNumericNormalizedForest global).cost≤(buildStoredNumericGraftedForest global).cost+338*parts.components.size+5 := by
  rw [buildStoredNumericNormalizedForest,Comp.bind_cost']
  have h := normalizeStoredNumericGraft_cost global (buildStoredNumericGraftedForest global).val
  omega

namespace StoredNumericNormalizedForest
variable {global} (out : StoredNumericNormalizedForest global)

 theorem bottleneck (u v : Fin parts.components.size) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v=
      forestBottleneckValue out.source.expansion.result.forest out.source.expansion.result.height
        out.source.expansion.result.terminalLeaf u v := by
  rw [out.result.bottleneck,out.flattened.bottleneck]

 theorem terminal_injective : Function.Injective out.result.terminalLeaf := by
  apply out.result.terminalLeaf_injective
  exact out.source.terminal_injective global.leaf_injective

 theorem terminal_leaf (s : Fin parts.components.size) : ∀u,out.result.forest.parent u≠some (out.result.terminalLeaf s) := by
  apply out.result.terminal_is_leaf
  apply out.flattened.terminal_leaf_preserved
  exact out.source.terminal_leaf global.leaf_injective global.leaf_is_leaf

 theorem terminal_zero (s : Fin parts.components.size) : out.result.height (out.result.terminalLeaf s)=0 := by
  rw [out.result.height_eq]
  change out.source.expansion.result.height (out.result.embed (out.result.terminalLeaf s))=0
  rw [out.result.embed_terminalLeaf]
  exact out.source.terminal_zero global.leaf_injective s

 theorem parent_positive : ∀u p,out.result.forest.parent u=some p→0<out.result.height p := by
  apply out.result.parent_height_positive
  apply out.flattened.parent_height_positive
  exact out.source.parent_positive

 theorem parent_strict (pair : PairBottleneckSemantics prep.radial.state.graph out.source.expansion.result.forest
      out.source.expansion.result.height out.source.stateLeaf) :
    ∀u p,out.result.forest.parent u=some p→ out.result.height u<out.result.height p := by
  apply out.result.flattened_height_parent_lt
  · exact out.source.height_parent pair
  · exact out.source.terminal_zero global.leaf_injective
  · exact out.source.parent_positive

noncomputable def stateLeaf (s : Fin prep.special.size) : Fin out.result.size :=
  out.result.terminalLeaf (parts.components.part s)

 theorem weighted_pair (pair : WeightedPairBottleneckSemantics prep.radial.state.graph out.source.expansion.result.forest
      out.source.expansion.result.height out.source.stateLeaf) :
    WeightedPairBottleneckSemantics prep.radial.state.graph out.result.forest out.result.height out.stateLeaf :=
  pair.transfer_queries out.result.forest out.result.height out.stateLeaf
    (fun s t =>out.bottleneck (parts.components.part s) (parts.components.part t))

 theorem terminal_descendant (u : Fin out.result.size) : ∃s,out.result.forest.IsAncestor u (out.result.terminalLeaf s) :=
  out.result.terminal_descendant u
 theorem nonterminal_children (u : Fin out.result.size) (hn : ∀s,out.result.terminalLeaf s≠u) :
    2≤(children out.result.forest u).length := out.result.nonterminal_children u hn
 theorem size_le : out.result.size≤2*parts.components.size := out.result.size_le
end StoredNumericNormalizedForest
end SSSP.Outer
