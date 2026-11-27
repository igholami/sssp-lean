import SSSP.Outer.StoredOwnerTreeReads
import SSSP.Outer.StoredAugmentedExitArcs
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

structure StoredOwnerParentEndpoints (v : {v : Fin G.n //v∉D.A}) where
  incoming : Fin data.size
  outgoing : Fin data.size
  incoming_valid : AugHasArc D cert hmst (.treeIn v) (data.index.symm incoming)
    (.treeInStep (ownerParentPrunedEdge D cert hmst v.val v.property))
  outgoing_valid : AugHasArc D cert hmst (data.index.symm outgoing) (.treeOut v)
    (.treeOutStep (ownerParentPrunedEdge D cert hmst v.val v.property))

noncomputable def readStoredOwnerPivotEndpoints (v : {v : Fin G.n //v∉D.A})
    (p : Fin G.n) (he : p=ownerParent D v.val v.property) (hp : p∈D.A) :
    Comp (StoredOwnerParentEndpoints data v) := by
  let incoming:=data.readOrdinary p .inNative rfl
  let outgoing:=data.readOrdinary p .outNative rfl
  have hcanonical : ownerParent D v.val v.property∈D.A:=he ▸ hp
  let endpoints : StoredOwnerParentEndpoints data v:={
    incoming:=incoming.val.val
    outgoing:=outgoing.val.val
    incoming_valid:=by
      rw [incoming.val.property,Equiv.symm_apply_apply]
      refine ⟨v,rfl,rfl,Or.inr ⟨hcanonical,?_⟩⟩
      exact congrArg (fun q=>AugState.ord ((outerRadialParams D cert hmst).inNativeState q)) he
    outgoing_valid:=by
      rw [outgoing.val.property,Equiv.symm_apply_apply]
      refine ⟨v,rfl,rfl,Or.inr ⟨hcanonical,?_⟩⟩
      exact congrArg (fun q=>AugState.ord ((outerRadialParams D cert hmst).outNativeState q)) he }
  let result:=Comp.emitN .arrayWrite 2 endpoints
  exact {val:=result.val,trace:=incoming.trace++outgoing.trace++result.trace}

noncomputable def readStoredOwnerNonpivotEndpoints (v : {v : Fin G.n //v∉D.A})
    (p : Fin G.n) (he : p=ownerParent D v.val v.property) (hp : p∉D.A) :
    Comp (StoredOwnerParentEndpoints data v) := by
  let incoming:=data.readTreeIn ⟨p,hp⟩
  let outgoing:=data.readTreeOut ⟨p,hp⟩
  have hcanonical : ownerParent D v.val v.property∉D.A:=he ▸ hp
  let endpoints : StoredOwnerParentEndpoints data v:={
    incoming:=incoming.val.val
    outgoing:=outgoing.val.val
    incoming_valid:=by
      rw [incoming.val.property,Equiv.symm_apply_apply]
      refine ⟨v,rfl,rfl,Or.inl ⟨hcanonical,?_⟩⟩
      exact congrArg AugState.treeIn (Subtype.ext he)
    outgoing_valid:=by
      rw [outgoing.val.property,Equiv.symm_apply_apply]
      refine ⟨v,rfl,rfl,Or.inl ⟨hcanonical,?_⟩⟩
      exact congrArg AugState.treeOut (Subtype.ext he) }
  let result:=Comp.emitN .arrayWrite 2 endpoints
  exact {val:=result.val,trace:=incoming.trace++outgoing.trace++result.trace}

@[simp] theorem readStoredOwnerPivotEndpoints_cost (v : {v : Fin G.n //v∉D.A})
    (p : Fin G.n) (he : p=ownerParent D v.val v.property) (hp : p∈D.A) :
    (readStoredOwnerPivotEndpoints data v p he hp).cost=12 := by
  simp only [readStoredOwnerPivotEndpoints,Comp.cost,List.length_append]
  change (data.readOrdinary p .inNative rfl).cost+(data.readOrdinary p .outNative rfl).cost+2=12
  have hi:=data.readOrdinary_cost p .inNative rfl
  have ho:=data.readOrdinary_cost p .outNative rfl
  omega

@[simp] theorem readStoredOwnerNonpivotEndpoints_cost (v : {v : Fin G.n //v∉D.A})
    (p : Fin G.n) (he : p=ownerParent D v.val v.property) (hp : p∉D.A) :
    (readStoredOwnerNonpivotEndpoints data v p he hp).cost=11 := by
  simp only [readStoredOwnerNonpivotEndpoints,Comp.cost,List.length_append]
  change (data.readTreeIn ⟨p,hp⟩).cost+(data.readTreeOut ⟨p,hp⟩).cost+2=11
  rw [StoredAugmentedStatePacking.readTreeIn_cost,StoredAugmentedStatePacking.readTreeOut_cost]

/-- Resolve the actual owner-parent ID through its stored pivot flag, using
the ordinary pivot copy or the corresponding allocated special state. -/
noncomputable def readStoredOwnerParentEndpoints (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (v : {v : Fin G.n //v∉D.A}) :
    Comp (StoredOwnerParentEndpoints data v) := by
  let parent:=tree.readParent v.val v.property
  let pivot:=Comp.emit .arrayRead (tables.pivots parent.val.val)
  let branch:=Comp.emit .branch pivot.val
  let endpoints:=if hp:branch.val=true then
      readStoredOwnerPivotEndpoints data v parent.val.val parent.val.property
        ((tables.pivots_correct parent.val.val).mp hp)
    else readStoredOwnerNonpivotEndpoints data v parent.val.val parent.val.property
      (fun h=>hp ((tables.pivots_correct parent.val.val).mpr h))
  exact {val:=endpoints.val,trace:=parent.trace++pivot.trace++branch.trace++endpoints.trace}

theorem readStoredOwnerParentEndpoints_cost (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (v : {v : Fin G.n //v∉D.A}) :
    (readStoredOwnerParentEndpoints data tables tree v).cost≤16 := by
  unfold readStoredOwnerParentEndpoints
  simp only [Comp.cost,List.length_append]
  change (tree.readParent v.val v.property).cost+1+1+(
    if hp:tables.pivots (tree.readParent v.val v.property).val.val=true then
      readStoredOwnerPivotEndpoints data v (tree.readParent v.val v.property).val.val
        (tree.readParent v.val v.property).val.property ((tables.pivots_correct _).mp hp)
    else readStoredOwnerNonpivotEndpoints data v (tree.readParent v.val v.property).val.val
      (tree.readParent v.val v.property).val.property (fun h=>hp ((tables.pivots_correct _).mpr h))).cost≤16
  split_ifs <;> rw [StoredOwnerTreeData.readParent_cost]
  · rw [readStoredOwnerPivotEndpoints_cost]
  · rw [readStoredOwnerNonpivotEndpoints_cost]
    omega
end SSSP.Outer
