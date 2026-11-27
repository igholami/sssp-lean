import SSSP.Outer.StoredAugmentedTreeArcs
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

noncomputable def ownerTreeInEndpoint (v : {v : Fin G.n //v∉D.A}) : AugState D cert hmst :=
  let p:=ownerParent D v.val v.property
  if hp:p∉D.A then .treeIn ⟨p,hp⟩ else .ord ((outerRadialParams D cert hmst).inNativeState p)

noncomputable def ownerTreeOutEndpoint (v : {v : Fin G.n //v∉D.A}) : AugState D cert hmst :=
  let p:=ownerParent D v.val v.property
  if hp:p∉D.A then .treeOut ⟨p,hp⟩ else .ord ((outerRadialParams D cert hmst).outNativeState p)

 theorem ownerTreeInEndpoint_unique (v : {v : Fin G.n //v∉D.A}) (y : AugState D cert hmst)
    (i : Fin (outerPrunedGraph D cert hmst).m)
    (h : AugHasArc D cert hmst (.treeIn v) y (.treeInStep i)) : y=ownerTreeInEndpoint v := by
  obtain ⟨w,hw,_,hp⟩:=h
  have he:v=w:=AugState.treeIn.inj hw
  subst w
  rcases hp with ⟨hn,hy⟩|⟨hn,hy⟩
  · simpa [ownerTreeInEndpoint,hn] using hy
  · simpa [ownerTreeInEndpoint,hn] using hy

 theorem ownerTreeOutEndpoint_unique (v : {v : Fin G.n //v∉D.A}) (x : AugState D cert hmst)
    (i : Fin (outerPrunedGraph D cert hmst).m)
    (h : AugHasArc D cert hmst x (.treeOut v) (.treeOutStep i)) : x=ownerTreeOutEndpoint v := by
  obtain ⟨w,hw,_,hp⟩:=h
  have he:v=w:=AugState.treeOut.inj hw
  subst w
  rcases hp with ⟨hn,hx⟩|⟨hn,hx⟩
  · simpa [ownerTreeOutEndpoint,hn] using hx
  · simpa [ownerTreeOutEndpoint,hn] using hx

 theorem scanStoredAugmentedTreeArcs_val (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (vertices : List {v : Fin G.n //v∉D.A}) :
    (scanStoredAugmentedTreeArcs data tables tree index vertices).val=vertices.flatMap (fun v=>
      [(readStoredAugmentedTreeArcs data tables tree index v).val.1,
       (readStoredAugmentedTreeArcs data tables tree index v).val.2]) := by
  induction vertices with
  | nil=>rfl
  | cons v rest ih=>simp only [scanStoredAugmentedTreeArcs,Comp.bind_val',Comp.emit_val,Comp.emitN_val,
      ih,List.flatMap_cons,List.cons_append,List.nil_append]

 theorem buildStoredAugmentedTreeArcs_members (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedTreeArcs data tables tree index v).val.1∈(buildStoredAugmentedTreeArcs data tables tree index).val ∧
    (readStoredAugmentedTreeArcs data tables tree index v).val.2∈(buildStoredAugmentedTreeArcs data tables tree index).val := by
  have hv : v∈data.nonpivots.attach.map (fun w=>⟨w.val,(data.nonpivots_complete w.val).mp w.property⟩) :=
    List.mem_map.mpr ⟨⟨v.val,(data.nonpivots_complete v.val).mpr v.property⟩,List.mem_attach _ _,rfl⟩
  rw [buildStoredAugmentedTreeArcs,scanStoredAugmentedTreeArcs_val]
  exact ⟨List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩⟩

 theorem readStoredAugmentedTreeArcs_in_source (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedTreeArcs data tables tree index v).val.1.source=data.index (.treeIn v):=
  (data.readTreeIn v).val.property

 theorem readStoredAugmentedTreeArcs_out_target (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedTreeArcs data tables tree index v).val.2.target=data.index (.treeOut v):=
  (data.readTreeOut v).val.property

 theorem readStoredAugmentedTreeArcs_in_kind (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedTreeArcs data tables tree index v).val.1.kind=
      .treeInStep (ownerParentPrunedEdge D cert hmst v.val v.property) :=
  congrArg AugArcKind.treeInStep (tree.readPrunedEdge hmst index v.val v.property).val.property

 theorem readStoredAugmentedTreeArcs_out_kind (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedTreeArcs data tables tree index v).val.2.kind=
      .treeOutStep (ownerParentPrunedEdge D cert hmst v.val v.property) :=
  congrArg AugArcKind.treeOutStep (tree.readPrunedEdge hmst index v.val v.property).val.property
end SSSP.Outer
