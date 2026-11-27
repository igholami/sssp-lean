import SSSP.Local.RuntimeLocalGlobalExpansion
import SSSP.Primitives.TerminalExpansionBottleneckCases

/-! Exact piecewise query semantics of the completed local forest: retain the
inner answer within a contracted component and the global answer between
components. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

 theorem bottleneck_inner (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (he : inner.global.val u=inner.global.val v) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height
      out.expansion.result.terminalLeaf u v=
    forestBottleneckValue inner.joined.expansion.result.forest inner.joined.expansion.result.height
      inner.joined.expansion.result.terminalLeaf u v := by
  have hc : inner.joined.expansion.result.forest.sameComponent (out.leaves.val u) (out.leaves.val v) := by
    rw [out.leaves.property u,out.leaves.property v]
    exact (inner.root_iff u v).mpr he
  have hh := out.expansion.bottleneck_inner (out.root_owner_injective inner packing global)
    (out.attachment_leaf inner packing global) hc
  have ht : out.leaves.val=inner.joined.expansion.result.terminalLeaf := funext out.leaves.property
  exact hh.trans (congrArg (fun leaves =>forestBottleneckValue inner.joined.expansion.result.forest
    inner.joined.expansion.result.height leaves u v) ht)

 theorem bottleneck_global (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hne : inner.global.val u≠inner.global.val v) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height
      out.expansion.result.terminalLeaf u v=
    (global.forest.index.query (Fin.castAdd packing.inverse.size (inner.global.val u))
      (Fin.castAdd packing.inverse.size (inner.global.val v))).val := by
  have hd : inner.joined.expansion.result.forest.lca (out.leaves.val u) (out.leaves.val v)=none := by
    apply (inner.joined.expansion.result.forest.lca_eq_none_iff _ _).mpr
    rw [out.leaves.property u,out.leaves.property v]
    exact fun hc =>hne ((inner.root_iff u v).mp hc)
  have hn : out.attachment u≠out.attachment v := by
    intro he
    rw [out.attachment_eq u,out.attachment_eq v] at he
    have hi : Function.Injective global.forest.index.leaf := global.leaf_injective
    have hh := hi he
    exact hne (Fin.ext (congrArg (fun x : Fin
      (computed.prepared.packing.arrays.inverse.size+packing.inverse.size) =>x.val) hh))
  have hh := out.expansion.bottleneck_cross (out.root_owner_injective inner packing global)
    (out.attachment_leaf inner packing global) hd hn
  have ha : out.attachment=(fun s =>global.forest.index.leaf
      (Fin.castAdd packing.inverse.size (inner.global.val s))) := funext out.attachment_eq
  have hbase := congrArg (fun leaves =>forestBottleneckValue global.forest.index.forest
    global.forest.index.height leaves u v) ha
  have hquery : forestBottleneckValue global.forest.index.forest global.forest.index.height
      (fun s =>global.forest.index.leaf (Fin.castAdd packing.inverse.size (inner.global.val s))) u v=
      (global.forest.index.query (Fin.castAdd packing.inverse.size (inner.global.val u))
        (Fin.castAdd packing.inverse.size (inner.global.val v))).val :=
    (global.forest.index.query_val _ _).symm
  exact hh.trans (hbase.trans hquery)

end RuntimeLocalGlobalExpansion
end SSSP.Local
