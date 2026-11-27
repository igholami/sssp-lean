import SSSP.Outer.OuterInnerConnectivity
import SSSP.Outer.OuterPrunedInnerForest

/-! Terminal pruning preserves the exact global-terminal components of the
computed inner forest. These erased certificates instantiate the actual
component-label and forest-expansion constructors. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (terminals : OuterGlobalTerminals p index parts)

theorem buildOuterPrunedInnerForest_root_iff (u v : Fin parts.size) :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    out.result.forest.rootOf (out.result.terminalLeaf u)=out.result.forest.rootOf (out.result.terminalLeaf v) ↔
      terminals.partition.part u=terminals.partition.part v := by
  let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  change out.result.forest.sameComponent (out.result.terminalLeaf u) (out.result.terminalLeaf v) ↔ _
  rw [OuterPrunedInnerForest.sameComponent]
  exact buildOuterInnerForest_root_iff p index parts terminals u v

theorem buildOuterPrunedInnerForest_label_consistent {q : ℕ}
    (label : Fin terminals.partition.size → Fin q) :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    ∀u v,out.result.forest.rootOf (out.result.terminalLeaf u)=out.result.forest.rootOf (out.result.terminalLeaf v) →
      label (terminals.partition.part u)=label (terminals.partition.part v) := by
  dsimp only
  intro u v he
  exact congrArg label ((buildOuterPrunedInnerForest_root_iff p index parts terminals u v).mp he)

end SSSP.Outer
