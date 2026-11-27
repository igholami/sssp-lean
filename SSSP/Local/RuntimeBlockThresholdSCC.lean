import SSSP.Local.RuntimeUnalignedSeparation
import SSSP.Local.RuntimeJoinConnectivity

/-! Actual stored block-tree paths give directed threshold SCCs. Unaligned
block fibers activate below half their retained attachment name. -/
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

 theorem runtimeBlock_thresholdSCC (hmst : T.IsMST) (B : Fin computed.prepared.partition.size)
    (W : ℝ) (hW : 0≤W)
    (hbound : ∀e∈(computed.trees B).block.tree.edges,(computed.trees B).block.graph.w e≤W)
    (u v : Fin (computed.trees B).block.graph.n) :
    DirThresholdSCC G T data.decomp (fun w =>w≤W)
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed u))
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed v)) := by
  obtain ⟨walk,hw⟩ := (computed.trees B).block.tree.connected u v
  have path : Relation.ReflTransGen
      (RuntimeJoinEdge G T data.decomp computed.prepared.packing.index computed.prepared.partition
        computed.prepared.arcs (fun B =>(computed.trees B).block) W)
      (.inl (computed.prepared.packing.index.symm ((computed.trees B).block.embed u)))
      (.inl (computed.prepared.packing.index.symm ((computed.trees B).block.embed v))) := by
    induction walk with
    | nil x => exact .refl
    | @cons x y z e hxy rest ih =>
      apply Relation.ReflTransGen.head ?_ (ih hw.2)
      exact ⟨B,x,y,e,hw.1,hxy,(computed.prepared.packing.index.apply_symm_apply _).symm,
        (computed.prepared.packing.index.apply_symm_apply _).symm,hbound e hw.1⟩
  exact (runtimeJoin_scc G T data.decomp computed.prepared.packing.index computed.prepared.partition
    computed.prepared.arcs computed.prepared.arcs_complete (fun B =>(computed.trees B).block)
    hmst W hW _ _).mp path

 theorem runtimeUnaligned_blockSCC (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (hns : 2≤(computed.trees B).block.graph.n)
    (hunaligned : (prelude.cutoffs.2 B).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (u v : Fin (computed.trees B).block.graph.n) :
    DirThresholdSCC G T data.decomp (fun w =>w≤key/2)
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed u))
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed v)) := by
  have hp := (p.block_name_bounds hmst hlarge B record name key hname hns).1
  exact runtimeBlock_thresholdSCC hmst B (key/2) (by positivity)
    (fun e _ => (runtimeUnaligned_edge_lt_halfName p prelude hmst hlarge B hns hunaligned
      record name key hname e).le) u v

end SSSP.Local
