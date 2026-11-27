import SSSP.Outer.StoredOwnerTreeEndpoints
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

/-- Read actual parent/state/edge caches and the original physical edge weight,
then copy both directed special owner-tree arcs. -/
noncomputable def readStoredAugmentedTreeArcs (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (v : {v : Fin G.n //v∉D.A}) : Comp (StoredAugmentedArc data × StoredAugmentedArc data) := by
  let endpoints:=readStoredOwnerParentEndpoints data tables tree v
  let childIn:=data.readTreeIn v
  let childOut:=data.readTreeOut v
  let edge:=tree.readPrunedEdge hmst index v.val v.property
  let original:=tree.readOriginalEdge v.val v.property
  let weight:=Comp.emit .arrayRead (G.w original.val.val)
  have hw : weight.val=(outerPrunedGraph D cert hmst).w edge.val.val := by
    rw [edge.val.property,ownerParentPrunedEdge_w]
    exact congrArg G.w original.val.property
  let inArc : StoredAugmentedArc data:={
    source:=childIn.val.val
    target:=endpoints.val.incoming
    kind:=.treeInStep edge.val.val
    length:=weight.val
    valid:=by
      rw [childIn.val.property,Equiv.symm_apply_apply,edge.val.property]
      exact endpoints.val.incoming_valid
    length_eq:=hw }
  let outArc : StoredAugmentedArc data:={
    source:=endpoints.val.outgoing
    target:=childOut.val.val
    kind:=.treeOutStep edge.val.val
    length:=weight.val
    valid:=by
      rw [childOut.val.property,Equiv.symm_apply_apply,edge.val.property]
      exact endpoints.val.outgoing_valid
    length_eq:=hw }
  let out:=Comp.emitN .arrayWrite 8 (inArc,outArc)
  exact {val:=out.val,trace:=endpoints.trace++childIn.trace++childOut.trace++edge.trace++original.trace++weight.trace++out.trace}

theorem readStoredAugmentedTreeArcs_cost (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (v : {v : Fin G.n //v∉D.A}) : (readStoredAugmentedTreeArcs data tables tree index v).cost≤41 := by
  have he:=readStoredOwnerParentEndpoints_cost data tables tree v
  have hi:=data.readTreeIn_cost v
  have ho:=data.readTreeOut_cost v
  have hp:=tree.readPrunedEdge_cost hmst index v.val v.property
  have hr:=tree.readOriginalEdge_cost v.val v.property
  simp only [readStoredAugmentedTreeArcs,Comp.cost,List.length_append]
  change (readStoredOwnerParentEndpoints data tables tree v).cost+(data.readTreeIn v).cost+
    (data.readTreeOut v).cost+(tree.readPrunedEdge hmst index v.val v.property).cost+
    (tree.readOriginalEdge v.val v.property).cost+1+8≤41
  omega

noncomputable def scanStoredAugmentedTreeArcs (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert) :
    List {v : Fin G.n //v∉D.A}→Comp (List (StoredAugmentedArc data))
  | []=>Comp.pure []
  | v::rest=>Comp.bind (Comp.emit .arrayRead v) fun v=>
      Comp.bind (readStoredAugmentedTreeArcs data tables tree index v) fun pair=>
      Comp.bind (scanStoredAugmentedTreeArcs tables tree index rest) fun tail=>
        Comp.emitN .arrayWrite 2 (pair.1::pair.2::tail)

theorem scanStoredAugmentedTreeArcs_cost (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (vertices : List {v : Fin G.n //v∉D.A}) :
    (scanStoredAugmentedTreeArcs data tables tree index vertices).cost≤44*vertices.length := by
  induction vertices with
  | nil=>rfl
  | cons v rest ih=>
    have hv:=readStoredAugmentedTreeArcs_cost data tables tree index v
    simp only [scanStoredAugmentedTreeArcs,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,List.length_cons]
    omega

noncomputable def buildStoredAugmentedTreeArcs (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert) : Comp (List (StoredAugmentedArc data)) :=
  scanStoredAugmentedTreeArcs data tables tree index (data.nonpivots.attach.map fun v=>
    ⟨v.val,(data.nonpivots_complete v.val).mp v.property⟩)

theorem buildStoredAugmentedTreeArcs_cost (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert) :
    (buildStoredAugmentedTreeArcs data tables tree index).cost≤44*G.n := by
  have hs:=scanStoredAugmentedTreeArcs_cost data tables tree index
    (data.nonpivots.attach.map fun v=>⟨v.val,(data.nonpivots_complete v.val).mp v.property⟩)
  have hn : data.nonpivots.length≤G.n := by simpa only [Fintype.card_fin] using data.nonpivots_nodup.length_le_card
  simp only [List.length_map,List.length_attach] at hs
  exact hs.trans (Nat.mul_le_mul_left _ hn)
end SSSP.Outer
