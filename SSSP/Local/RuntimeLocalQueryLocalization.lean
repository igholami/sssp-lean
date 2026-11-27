import SSSP.Local.RuntimeLocalGlobalLeaves
import SSSP.Local.RuntimeLocalGlobalBottleneck
import SSSP.Local.RuntimeGlobalParentActivation
import SSSP.Local.LeafBottleneckHeightBound

/-! Parent height gaps keep sub-attachment terminal queries inside their
actual retained global fiber. -/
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
 {hlarge : 2*(L G.n)^4<G.n} {inner : RuntimeLocalInnerData p prelude hlarge}
 {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}
namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)

theorem weak_query_global_parent (s t : Fin computed.prepared.packing.arrays.inverse.size)
 (H : ℝ) (hne : inner.global.val s≠inner.global.val t)
 (hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
   out.expansion.result.terminalLeaf s t≤(H : WithTop ℝ)) :
 ∃parent,global.forest.index.forest.parent (global.forest.index.leaf
   (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude inner.representative s)))=some parent ∧
   global.forest.index.height parent≤H := by
 let x := Fin.castAdd packing.inverse.size (inner.global.val s)
 let y := Fin.castAdd packing.inverse.size (inner.global.val t)
 have hn : x≠y := fun he =>hne (Fin.ext (congrArg (fun z : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size) =>z.val) he))
 have hh : forestBottleneckValue global.forest.index.forest global.forest.index.height global.forest.index.leaf x y≤(H : WithTop ℝ) :=
   (global.forest.index.query_val x y).symm.le.trans ((out.bottleneck_global s t hne).symm.le.trans hq)
 obtain ⟨parent,hp,hh⟩ := leaf_parent_height_le_query global.forest.index.forest global.forest.index.height
   global.forest.index.leaf global.leaf_injective global.leaf_is_leaf global.height_parent x y hn H hh
 refine ⟨parent,?_,hh⟩
 simpa only [x,inner.global.property s] using hp

theorem weak_query_same_unaligned_global (hmst : T.IsMST)
 (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
 (originals : global.events.map ClassifiedJoinRecord.original=
  runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
 (s t : Fin computed.prepared.packing.arrays.inverse.size) (H : ℝ)
 (unaligned : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID=none)
 (hcap : ∀record name key,p.blockNames (computed.prepared.partition.stateBlock s)=some (record,name,key) →H<key/2)
 (hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
   out.expansion.result.terminalLeaf s t≤(H : WithTop ℝ)) : inner.global.val s=inner.global.val t := by
 by_contra hne
 obtain ⟨parent,hp,hh⟩ := out.weak_query_global_parent s t H hne hq
 obtain ⟨record,name,key,hname⟩ := runtimeGlobal_unalignedParent_named p prelude inner.tiny.source
   inner.representative packing hmst hlarge cuts hcuts global originals s unaligned parent hp
 have hlo := runtimeGlobal_unalignedParent_ge_halfName p prelude inner.tiny.source inner.representative
   packing hmst hlarge cuts hcuts global originals s unaligned record name key hname parent hp
 exact (not_lt_of_ge (hlo.trans hh)) (hcap record name key hname)

theorem weak_query_same_aligned_global (hmst : T.IsMST)
 (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
 (originals : global.events.map ClassifiedJoinRecord.original=
  runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
 (s t : Fin computed.prepared.packing.arrays.inverse.size) (H : ℝ)
 (i : Fin p.grid.grid.len)
 (aligned : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID=some i)
 (hcap : H<(prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).value)
 (hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
   out.expansion.result.terminalLeaf s t≤(H : WithTop ℝ)) : inner.global.val s=inner.global.val t := by
 by_contra hne
 obtain ⟨parent,hp,hh⟩ := out.weak_query_global_parent s t H hne hq
 have hlo := runtimeGlobal_alignedParent_ge_cutoff p prelude inner.tiny.source inner.representative
   packing hmst hlarge cuts hcuts global originals _ i aligned s rfl parent hp
 exact (not_lt_of_ge (hlo.trans hh)) hcap
end RuntimeLocalGlobalExpansion
end SSSP.Local
