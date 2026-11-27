import SSSP.Outer.StoredNumericGlobalEvents
import SSSP.Outer.StoredNumericInnerConnectivity
import SSSP.Primitives.TerminalForestExpansion
import SSSP.Primitives.ForestLeafExpansionProperties

/-! Expand the actually returned global reconstruction forest by the inner
part forest. Attachment labels are materialized with two reads and one write
per part before the generic counted forest expansion runs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildStoredNumericPrunedInnerForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  (global : StoredNumericGlobalClassForest prelude parts)

noncomputable def readNumericGraftLabel (part : Fin parts.components.size) :
    Comp (Fin (global.terminals.partition.size+G.n+global.forest.records.length)) :=
  Comp.bind (Comp.emit .arrayRead (global.terminals.partition.part part)) fun terminal =>
  Comp.bind (Comp.emit .arrayRead (global.forest.index.leaf (Fin.castAdd G.n terminal))) fun leaf =>
    Comp.emit .arrayWrite leaf

@[simp] theorem readNumericGraftLabel_val (part : Fin parts.components.size) :
    (readNumericGraftLabel global part).val=
      global.forest.index.leaf (Fin.castAdd G.n (global.terminals.partition.part part)) := rfl

@[simp] theorem readNumericGraftLabel_cost (part : Fin parts.components.size) :
    (readNumericGraftLabel global part).cost=3 := rfl

noncomputable def buildNumericGraftLabels :
    Comp (Fin parts.components.size → Fin (global.terminals.partition.size+G.n+global.forest.records.length)) :=
  buildDependentTable (readNumericGraftLabel global)

@[simp] theorem buildNumericGraftLabels_val (part : Fin parts.components.size) :
    (buildNumericGraftLabels global).val part=
      global.forest.index.leaf (Fin.castAdd G.n (global.terminals.partition.part part)) := by
  rw [buildNumericGraftLabels,buildDependentTable_val,readNumericGraftLabel_val]

@[simp] theorem buildNumericGraftLabels_cost : (buildNumericGraftLabels global).cost=5*parts.components.size := by
  rw [buildNumericGraftLabels,buildDependentTable_cost]
  simp only [readNumericGraftLabel_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega

attribute [local irreducible] buildNumericGraftLabels

theorem numericGraftLabels_consistent
    (inner : StoredNumericPrunedInnerForest prelude parts)
    (labels : Fin parts.components.size → Fin (global.terminals.partition.size+G.n+global.forest.records.length))
    (hlabel : ∀part,labels part=global.forest.index.leaf (Fin.castAdd G.n (global.terminals.partition.part part))) :
    ∀u v,inner.result.forest.rootOf (inner.result.terminalLeaf u)=
      inner.result.forest.rootOf (inner.result.terminalLeaf v) → labels u=labels v := by
  intro u v he
  rw [hlabel u,hlabel v]
  have hroot := inner.sameComponent global.terminals u v
  change _ ↔ _ at hroot
  exact congrArg global.forest.index.leaf (congrArg (Fin.castAdd G.n) (hroot.mp he))

structure StoredNumericGraftedForest where
  inner : StoredNumericPrunedInnerForest prelude parts
  inner_eq : inner=(buildStoredNumericPrunedInnerForest prelude parts).val
  labels : Fin parts.components.size → Fin (global.terminals.partition.size+G.n+global.forest.records.length)
  labels_eq : ∀part,labels part=global.forest.index.leaf (Fin.castAdd G.n (global.terminals.partition.part part))
  expansion : TerminalForestExpansion global.forest.index.forest inner.result.forest
    global.forest.index.height inner.result.height inner.result.terminalLeaf labels

noncomputable def buildStoredNumericGraftedForest : Comp (StoredNumericGraftedForest global) :=
  Comp.bindWith (buildStoredNumericPrunedInnerForest prelude parts) fun inner hinner =>
  Comp.bindWith (buildNumericGraftLabels global) fun labels hlabels => by
    have hlabel : ∀part,labels part=global.forest.index.leaf (Fin.castAdd G.n (global.terminals.partition.part part)) := by
      intro part
      rw [hlabels]
      exact buildNumericGraftLabels_val global part
    exact Comp.map (fun expansion => ⟨inner,hinner,labels,hlabel,expansion⟩)
      (buildTerminalForestExpansion global.forest.index.forest inner.result.forest
        global.forest.index.height inner.result.height inner.result.terminalLeaf labels
        (numericGraftLabels_consistent global inner labels hlabel) (inner.result.terminal_descendant))

theorem buildStoredNumericGraftedForest_cost :
    (buildStoredNumericGraftedForest global).cost ≤
      (buildStoredNumericPrunedInnerForest prelude parts).cost+
      192*(global.terminals.partition.size+G.n+global.forest.records.length)+478*parts.components.size+6 := by
  let inner := (buildStoredNumericPrunedInnerForest prelude parts).val
  let labels := (buildNumericGraftLabels global).val
  have hlabel := buildNumericGraftLabels_val global
  have hc := buildTerminalForestExpansion_cost global.forest.index.forest inner.result.forest
    global.forest.index.height inner.result.height inner.result.terminalLeaf labels
    (numericGraftLabels_consistent global inner labels hlabel)
    (inner.result.terminal_descendant)
  have hs := inner.result.size_le
  change inner.result.packing.size≤2*parts.components.size at hs
  unfold buildStoredNumericGraftedForest
  rw [Comp.bindWith_cost,Comp.bindWith_cost]
  change (buildStoredNumericPrunedInnerForest prelude parts).cost+
    ((buildNumericGraftLabels global).cost+
      (buildTerminalForestExpansion global.forest.index.forest inner.result.forest
        global.forest.index.height inner.result.height inner.result.terminalLeaf labels
        (numericGraftLabels_consistent global inner labels hlabel)
        (inner.result.terminal_descendant)).cost) ≤ _
  rw [buildNumericGraftLabels_cost]
  omega

theorem StoredNumericGraftedForest.owner_roots_injective (out : StoredNumericGraftedForest global)
    (hleaf : Function.Injective global.forest.index.leaf)
    (u v : Fin out.inner.result.size)
    (hu : out.inner.result.forest.parent u=none) (hv : out.inner.result.forest.parent v=none)
    (he : out.expansion.labels.owner u=out.expansion.labels.owner v) : u=v := by
  apply ForestComponentLabels.roots_injective out.inner.result.forest out.inner.result.terminalLeaf out.labels
    out.expansion.labels (out.inner.result.terminal_descendant)
    ?_ hu hv he
  intro a b hab
  rw [out.labels_eq a,out.labels_eq b] at hab
  have hcast := hleaf hab
  have hids : global.terminals.partition.part a=global.terminals.partition.part b := by
    apply Fin.ext
    exact congrArg (fun z : Fin (global.terminals.partition.size+G.n) => z.val) hcast
  have hr := out.inner.sameComponent global.terminals a b
  change _ ↔ _ at hr
  exact hr.mpr hids

theorem StoredNumericGraftedForest.owner_is_leaf (out : StoredNumericGraftedForest global)
    (hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t))
    (r : Fin out.inner.result.size) (q : Fin (global.terminals.partition.size+G.n+global.forest.records.length)) :
    global.forest.index.forest.parent q≠some (out.expansion.labels.owner r) := by
  obtain ⟨t,ht⟩ := out.inner.result.terminal_descendant r
  rw [out.expansion.labels.descendant r t ht,out.labels_eq t]
  exact hleaf _ q

theorem StoredNumericGraftedForest.sameComponent (out : StoredNumericGraftedForest global) (u v : Fin parts.components.size) :
    out.expansion.result.forest.sameComponent (out.expansion.result.terminalLeaf u)
      (out.expansion.result.terminalLeaf v) ↔
    global.forest.index.forest.sameComponent
      (global.forest.index.leaf (Fin.castAdd G.n (global.terminals.partition.part u)))
      (global.forest.index.leaf (Fin.castAdd G.n (global.terminals.partition.part v))) := by
  let base := global.forest.index.forest
  let inner := out.inner.result.forest
  let owner := out.expansion.labels.owner
  have howner : ∀a b,inner.parent a=some b → owner b=owner a :=
    fun a b hp => (out.expansion.labels.parent a b hp).symm
  have hr : ∀s,out.expansion.forest.rootOf (out.expansion.leaf s)=
      Fin.castAdd out.inner.result.size (base.rootOf (out.labels s)) := by
    intro s
    rw [out.expansion.forest_eq,out.expansion.leaf_eq s]
    have h := ForestLeafExpansion.rootOf_image base inner owner howner (out.inner.result.terminalLeaf s)
    have ho : owner (out.inner.result.terminalLeaf s)=out.labels s :=
      out.expansion.labels.descendant _ s (inner.isAncestor_refl _)
    simpa only [ho] using h
  rw [TerminalForestExpansion.sameComponent]
  change out.expansion.forest.rootOf (out.expansion.leaf u)=out.expansion.forest.rootOf (out.expansion.leaf v) ↔ _
  rw [hr u,hr v,out.labels_eq u,out.labels_eq v]
  constructor
  · intro he
    apply Fin.ext
    exact congrArg (fun z : Fin (global.terminals.partition.size+G.n+global.forest.records.length+out.inner.result.size) => z.val) he
  · intro he
    exact congrArg (Fin.castAdd out.inner.result.size) he

end SSSP.Outer
