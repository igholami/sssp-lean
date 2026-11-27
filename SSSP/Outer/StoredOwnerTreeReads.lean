import SSSP.Outer.StoredOwnerTreeData
import SSSP.Outer.StoredPrunedEdgeIndex
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} (data : StoredOwnerTreeData D)

noncomputable def StoredOwnerTreeData.readParent (v : Fin G.n) (hv : v∉D.A) :
    Comp {p : Fin G.n //p=ownerParent D v hv} := by
  let lookup:=Comp.emit .arrayRead (data.parent v)
  let branch:=Comp.emit .branch lookup.val
  have present : branch.val.isSome=true := by rw [show branch.val=some (ownerParent D v hv) from data.nonpivot_parent v hv];rfl
  let p:=branch.val.get present
  have he : p=ownerParent D v hv := by
    exact Option.some.inj ((Option.some_get present).trans (data.nonpivot_parent v hv))
  exact {val:=⟨p,he⟩,trace:=lookup.trace++branch.trace}

noncomputable def StoredOwnerTreeData.readOriginalEdge (v : Fin G.n) (hv : v∉D.A) :
    Comp {e : Fin G.m //e=ownerParentEdge D v hv} := by
  let lookup:=Comp.emit .arrayRead (data.edge v)
  let branch:=Comp.emit .branch lookup.val
  have present : branch.val.isSome=true := by rw [show branch.val=some (ownerParentEdge D v hv) from data.nonpivot_edge v hv];rfl
  let e:=branch.val.get present
  have he : e=ownerParentEdge D v hv := by
    exact Option.some.inj ((Option.some_get present).trans (data.nonpivot_edge v hv))
  exact {val:=⟨e,he⟩,trace:=lookup.trace++branch.trace}

@[simp] theorem StoredOwnerTreeData.readParent_cost (v : Fin G.n) (hv : v∉D.A) :
    (data.readParent v hv).cost=2:=rfl

@[simp] theorem StoredOwnerTreeData.readOriginalEdge_cost (v : Fin G.n) (hv : v∉D.A) :
    (data.readOriginalEdge v hv).cost=2:=rfl

noncomputable def StoredOwnerTreeData.readPrunedEdge
    {cert : RouteCertificate (projectedPivotGraph D)} (hmst : T.IsMST)
    (index : StoredPrunedEdgeIndex D cert) (v : Fin G.n) (hv : v∉D.A) :
    Comp {e : Fin (outerPrunedGraph D cert hmst).m //e=ownerParentPrunedEdge D cert hmst v hv} := by
  let original:=data.readOriginalEdge v hv
  have hm : original.val.val∈outerPrunedEdgeList D cert := by
    rw [original.val.property]
    exact ownerForest_edge_mem_outerPrunedEdgeList D cert hmst (ownerParentEdge_spec D hv).1
  let pruned:=index.read original.val.val hm
  have he : pruned.val.val=ownerParentPrunedEdge D cert hmst v hv := by
    apply outerPrunedOrigEdge_inj D cert
    exact pruned.val.property.trans (original.val.property.trans (outerPrunedOrigEdge_ownerParent D cert hmst v hv).symm)
  exact {val:=⟨pruned.val.val,he⟩,trace:=original.trace++pruned.trace}

@[simp] theorem StoredOwnerTreeData.readPrunedEdge_cost
    {cert : RouteCertificate (projectedPivotGraph D)} (hmst : T.IsMST)
    (index : StoredPrunedEdgeIndex D cert) (v : Fin G.n) (hv : v∉D.A) :
    (data.readPrunedEdge hmst index v hv).cost=5 := by
  simp only [StoredOwnerTreeData.readPrunedEdge,Comp.cost,List.length_append]
  change (data.readOriginalEdge v hv).cost+(index.read _ _).cost=5
  rw [StoredOwnerTreeData.readOriginalEdge_cost,StoredPrunedEdgeIndex.read_cost]
end SSSP.Outer
