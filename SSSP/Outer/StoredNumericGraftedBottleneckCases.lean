import SSSP.Outer.StoredNumericGraftedForest
import SSSP.Primitives.TerminalExpansionBottleneckCases

/-! Exact componentwise bottleneck cases of the actual outer graft. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  {global : StoredNumericGlobalClassForest prelude parts} (out : StoredNumericGraftedForest global)
  (hinj : Function.Injective global.forest.index.leaf)
  (hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t))

include hinj hleaf in
theorem StoredNumericGraftedForest.inner_bottleneck_value (u v : Fin parts.components.size)
    (same : global.terminals.partition.part u=global.terminals.partition.part v) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v=
      forestBottleneckValue out.inner.result.forest out.inner.result.height out.inner.result.terminalLeaf u v := by
  have hroot := out.inner.sameComponent global.terminals u v
  change _ ↔ _ at hroot
  exact out.expansion.bottleneck_inner (StoredNumericGraftedForest.owner_roots_injective global out hinj)
    (StoredNumericGraftedForest.owner_is_leaf global out hleaf) (hroot.mpr same)

include hinj hleaf in
theorem StoredNumericGraftedForest.cross_bottleneck_value (u v : Fin parts.components.size)
    (different : global.terminals.partition.part u≠global.terminals.partition.part v) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v=
      (global.forest.index.query (Fin.castAdd G.n (global.terminals.partition.part u))
        (Fin.castAdd G.n (global.terminals.partition.part v))).val := by
  have hroot := out.inner.sameComponent global.terminals u v
  change _ ↔ _ at hroot
  have hnone : out.inner.result.forest.lca (out.inner.result.terminalLeaf u) (out.inner.result.terminalLeaf v)=none :=
    (out.inner.result.forest.lca_eq_none_iff _ _).mpr (fun hc => different (hroot.mp hc))
  have hlabel : out.labels u≠out.labels v := by
    intro he
    rw [out.labels_eq u,out.labels_eq v] at he
    have hh := hinj he
    apply different
    apply Fin.ext
    exact congrArg (fun t : Fin (global.terminals.partition.size+G.n) => t.val) hh
  rw [out.expansion.bottleneck_cross (StoredNumericGraftedForest.owner_roots_injective global out hinj)
    (StoredNumericGraftedForest.owner_is_leaf global out hleaf) hnone hlabel,KruskalMergeIndex.query_val]
  unfold forestBottleneckValue
  rw [out.labels_eq u,out.labels_eq v]
  rfl

end SSSP.Outer
