import SSSP.Local.RuntimeLocalGlobalExpansion
import SSSP.Local.ClassedJoinForestConnectivity

/-! Connectivity of the final implemented local forest is precisely that of
the actual global event stream on computed contracted state identifiers. -/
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

 theorem root_global (s : Fin computed.prepared.packing.arrays.inverse.size) :
    out.expansion.forest.rootOf (out.expansion.leaf s)=
      Fin.castAdd inner.joined.expansion.result.size
        (global.forest.index.forest.rootOf
          (global.forest.index.leaf (Fin.castAdd packing.inverse.size (inner.global.val s)))) := by
  rw [out.expansion.forest_eq,out.expansion.leaf_eq,ForestLeafExpansion.rootOf_image]
  have he := out.expansion.labels.descendant (out.leaves.val s) s
    (inner.joined.expansion.result.forest.isAncestor_refl _)
  rw [he,out.attachment_eq s]

 theorem connected (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    out.expansion.result.forest.sameComponent (out.expansion.result.terminalLeaf u)
      (out.expansion.result.terminalLeaf v) ↔
    ufEquiv (global.events.map fun event =>UFOp.union event.original.1 event.original.2.1)
      (Fin.castAdd packing.inverse.size (inner.global.val u))
      (Fin.castAdd packing.inverse.size (inner.global.val v)) := by
  have hs := TerminalForestExpansion.sameComponent global.forest.index.forest inner.joined.expansion.result.forest
    global.forest.index.height inner.joined.expansion.result.height out.leaves.val out.attachment out.expansion u v
  have hc : out.expansion.forest.sameComponent (out.expansion.leaf u) (out.expansion.leaf v) ↔
      global.forest.index.forest.sameComponent
        (global.forest.index.leaf (Fin.castAdd packing.inverse.size (inner.global.val u)))
        (global.forest.index.leaf (Fin.castAdd packing.inverse.size (inner.global.val v))) := by
    change out.expansion.forest.rootOf _=out.expansion.forest.rootOf _ ↔_
    rw [out.root_global u,out.root_global v]
    constructor
    · intro he
      apply Fin.ext
      exact congrArg (fun w : Fin
        (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+global.forest.records.length+
          inner.joined.expansion.result.size) =>w.val) he
    · intro he
      exact congrArg (Fin.castAdd inner.joined.expansion.result.size) he
  apply hs.trans (hc.trans ?_)
  rw [global.forest_eq]
  exact buildClassedJoinForest_connected global.events _ _

end RuntimeLocalGlobalExpansion
end SSSP.Local
