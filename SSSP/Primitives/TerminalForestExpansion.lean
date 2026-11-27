import SSSP.Primitives.ForestComponentLabels
import SSSP.Primitives.ForestLeafExpansionHeights
import SSSP.Primitives.ForestHeightFlattening
import SSSP.Primitives.TerminalForestPruningWitnesses
import SSSP.Primitives.TerminalPrunedBottleneck

/-! Complete terminal expansion: compute component labels, copy parent/depth
and real heights, materialize terminal images, suppress equal-height chains
and prune unused slots. The
constructor retains every trace; component consistency is a correctness proof. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {n k s : ℕ} (base : RootedForest n) (inner : RootedForest k)
    (baseHeight : Fin n → ℝ) (innerHeight : Fin k → ℝ)
    (terminal : Fin s → Fin k) (label : Fin s → Fin n)

noncomputable def copyExpandedTerminal (owner : Fin k → Fin n) (v : Fin s) : Comp (Fin (n+k)) :=
  Comp.bind (Comp.emit .arrayRead (terminal v)) fun leaf =>
    Comp.bind (readExpandedLocalImage inner owner leaf) fun image => Comp.emit .arrayWrite image

@[simp] theorem copyExpandedTerminal_val (owner : Fin k → Fin n) (v : Fin s) :
    (copyExpandedTerminal inner terminal owner v).val = expandedLocalImage inner owner (terminal v) := by
  simp only [copyExpandedTerminal,Comp.bind_val',Comp.emit_val,readExpandedLocalImage_val]

@[simp] theorem copyExpandedTerminal_cost (owner : Fin k → Fin n) (v : Fin s) :
    (copyExpandedTerminal inner terminal owner v).cost = 5 := by
  simp only [copyExpandedTerminal,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,readExpandedLocalImage_cost]

structure TerminalForestExpansion where
  labels : ForestComponentLabels inner terminal label
  forest : RootedForest (n+k)
  height : Fin (n+k) → ℝ
  leaf : Fin s → Fin (n+k)
  leaf_eq : ∀v,leaf v = expandedLocalImage inner labels.owner (terminal v)
  forest_eq : forest = (buildExpandedForest base inner labels.owner
    (fun v p hp => (labels.parent v p hp).symm)).val
  height_eq : height = (buildExpansionHeights inner labels.owner innerHeight baseHeight).val
  flattened : HeightFlattenedForest forest leaf height
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest leaf height

noncomputable def buildTerminalForestExpansion
    (consistent : ∀u v,inner.rootOf (terminal u)=inner.rootOf (terminal v) → label u=label v)
    (complete : ∀v,∃t,inner.IsAncestor v (terminal t)) :
    Comp (TerminalForestExpansion base inner baseHeight innerHeight terminal label) :=
  Comp.bind (buildForestComponentLabels inner terminal label consistent complete) fun labels =>
    let forest := buildExpandedForest base inner labels.owner (fun v p hp => (labels.parent v p hp).symm)
    let height := buildExpansionHeights inner labels.owner innerHeight baseHeight
    let leaf := buildDependentTable (copyExpandedTerminal inner terminal labels.owner)
    let flat := flattenForestHeights forest.val leaf.val height.val
    let result := TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest leaf.val height.val
    { val := ⟨labels,forest.val,height.val,leaf.val,
        (by intro v;rw [buildDependentTable_val,copyExpandedTerminal_val]),rfl,rfl,flat.val,result.val⟩
      trace := forest.trace++height.trace++leaf.trace++flat.trace++result.trace }

 theorem buildTerminalForestExpansion_cost
    (consistent : ∀u v,inner.rootOf (terminal u)=inner.rootOf (terminal v) → label u=label v)
    (complete : ∀v,∃t,inner.IsAncestor v (terminal t)) :
    (buildTerminalForestExpansion base inner baseHeight innerHeight terminal label consistent complete).cost ≤
      192*n+229*k+15*s+6 := by
  let labels := buildForestComponentLabels inner terminal label consistent complete
  let forest := buildExpandedForest base inner labels.val.owner (fun v p hp => (labels.val.parent v p hp).symm)
  let height := buildExpansionHeights inner labels.val.owner innerHeight baseHeight
  let leaf := buildDependentTable (copyExpandedTerminal inner terminal labels.val.owner)
  let flat := flattenForestHeights forest.val leaf.val height.val
  let result := TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest leaf.val height.val
  have hl := buildForestComponentLabels_cost inner terminal label consistent complete
  have hf := buildExpandedForest_cost base inner labels.val.owner (fun v p hp => (labels.val.parent v p hp).symm)
  have hh := buildExpansionHeights_cost inner labels.val.owner innerHeight baseHeight
  have ht : leaf.cost = 7*s := by
    rw [buildDependentTable_cost]
    simp only [copyExpandedTerminal_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  have hflat := flattenForestHeights_cost forest.val leaf.val height.val
  have hp := TerminalForestPruning.buildTerminalPrunedForest_cost flat.val.rewired.forest leaf.val height.val
  change labels.cost ≤ _ at hl
  change forest.cost ≤ _ at hf
  change height.cost ≤ _ at hh
  change flat.cost ≤ _ at hflat
  change result.cost ≤ _ at hp
  unfold buildTerminalForestExpansion
  rw [Comp.bind_cost']
  simp only [Comp.cost,List.length_append]
  change labels.cost+(forest.cost+height.cost+leaf.cost+flat.cost+result.cost) ≤ _
  omega

theorem TerminalForestExpansion.bottleneck
    (out : TerminalForestExpansion base inner baseHeight innerHeight terminal label) (u v : Fin s) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v =
      forestBottleneckValue out.forest out.height out.leaf u v := by
  rw [out.result.bottleneck,out.flattened.bottleneck]

theorem TerminalForestExpansion.sameComponent
    (out : TerminalForestExpansion base inner baseHeight innerHeight terminal label) (u v : Fin s) :
    out.result.forest.sameComponent (out.result.terminalLeaf u) (out.result.terminalLeaf v) ↔
      out.forest.sameComponent (out.leaf u) (out.leaf v) := by
  rw [←out.flattened.sameComponent]
  have h := out.result.lca_raw u v
  rw [←not_iff_not]
  rw [←out.result.forest.lca_eq_none_iff,←out.flattened.rewired.forest.lca_eq_none_iff]
  rw [←h,Option.map_eq_none_iff]

theorem TerminalForestExpansion.terminal_descendant
    (out : TerminalForestExpansion base inner baseHeight innerHeight terminal label)
    (v : Fin out.result.size) : ∃t,out.result.forest.IsAncestor v (out.result.terminalLeaf t) :=
  out.result.terminal_descendant v

end SSSP.Primitives
