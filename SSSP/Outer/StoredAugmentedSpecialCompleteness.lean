import SSSP.Outer.StoredAugmentedEnterArcs
import SSSP.Outer.StoredAugmentedTreeArcSemantics
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

 def StoredAugmentedArc.matches (arc : StoredAugmentedArc data)
    (x y : AugState D cert hmst) (kind : AugArcKind (outerPrunedGraph D cert hmst).m) : Prop :=
  arc.source=data.index x ∧ arc.target=data.index y ∧ arc.kind=kind

 theorem storedEnterArcs_complete (tables : AuxEdgeTables D cert)
    (x y : AugState D cert hmst) (h : AugHasArc D cert hmst x y .enterTreeIn) :
    ∃arc∈(buildStoredAugmentedEnterArcs data tables).val,StoredAugmentedArc.matches data arc x y .enterTreeIn := by
  obtain ⟨z,v,hx,hy,hphys,hin⟩:=h
  have hphys' : z.val.1=v.val:=hphys
  have hn : z.val.1∉D.A:=fun hm=>v.property (hphys' ▸ hm)
  let arc:=(makeStoredAugmentedEnterArc data z hn hin).val
  have hsource : arc.source=data.index (.ord z):=(data.readOrdinary z.val.1 z.val.2 z.property).val.property
  have htarget : arc.target=data.index (.treeIn v) :=
    (data.readTreeIn ⟨z.val.1,hn⟩).val.property.trans
      (congrArg (fun w=>data.index (.treeIn w)) (Subtype.ext hphys))
  exact ⟨arc,buildStoredAugmentedEnterArcs_complete data tables z hn hin,
    hsource.trans (congrArg data.index hx).symm,htarget.trans (congrArg data.index hy).symm,rfl⟩

 theorem storedExitArcs_complete (x y : AugState D cert hmst)
    (h : AugHasArc D cert hmst x y .exitTreeOut) :
    ∃arc∈(buildStoredAugmentedExitArcs data).val,StoredAugmentedArc.matches data arc x y .exitTreeOut := by
  obtain ⟨v,hx,hy⟩:=h
  refine ⟨(readStoredAugmentedExitArc data v).val,buildStoredAugmentedExitArcs_complete data v,?_,?_,rfl⟩
  · exact (readStoredAugmentedExitArc_source data v).trans (congrArg data.index hx).symm
  · exact (readStoredAugmentedExitArc_target data v).trans (congrArg data.index hy).symm

 theorem storedTreeInArcs_complete (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (x y : AugState D cert hmst) (i : Fin (outerPrunedGraph D cert hmst).m)
    (h : AugHasArc D cert hmst x y (.treeInStep i)) :
    ∃arc∈(buildStoredAugmentedTreeArcs data tables tree index).val,StoredAugmentedArc.matches data arc x y (.treeInStep i) := by
  obtain ⟨v,hx,hi,hrest⟩:=h
  let arc:=(readStoredAugmentedTreeArcs data tables tree index v).val.1
  have hs : arc.source=data.index (.treeIn v):=readStoredAugmentedTreeArcs_in_source data tables tree index v
  have hk : arc.kind=.treeInStep (ownerParentPrunedEdge D cert hmst v.val v.property):=
    readStoredAugmentedTreeArcs_in_kind data tables tree index v
  have hv:=arc.valid
  rw [hs,Equiv.symm_apply_apply,hk] at hv
  have hactual:=ownerTreeInEndpoint_unique v (data.index.symm arc.target) _ hv
  have hspec:=ownerTreeInEndpoint_unique v y i (by exact ⟨v,rfl,hi,hrest⟩)
  have ht : arc.target=data.index y :=
    (data.index.apply_symm_apply arc.target).symm.trans (congrArg data.index (hactual.trans hspec.symm))
  exact ⟨arc,(buildStoredAugmentedTreeArcs_members data tables tree index v).1,
    hs.trans (congrArg data.index hx).symm,ht,hk.trans (congrArg AugArcKind.treeInStep hi.symm)⟩

 theorem storedTreeOutArcs_complete (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (x y : AugState D cert hmst) (i : Fin (outerPrunedGraph D cert hmst).m)
    (h : AugHasArc D cert hmst x y (.treeOutStep i)) :
    ∃arc∈(buildStoredAugmentedTreeArcs data tables tree index).val,StoredAugmentedArc.matches data arc x y (.treeOutStep i) := by
  obtain ⟨v,hy,hi,hrest⟩:=h
  let arc:=(readStoredAugmentedTreeArcs data tables tree index v).val.2
  have ht : arc.target=data.index (.treeOut v):=readStoredAugmentedTreeArcs_out_target data tables tree index v
  have hk : arc.kind=.treeOutStep (ownerParentPrunedEdge D cert hmst v.val v.property):=
    readStoredAugmentedTreeArcs_out_kind data tables tree index v
  have hv:=arc.valid
  rw [ht,Equiv.symm_apply_apply,hk] at hv
  have hactual:=ownerTreeOutEndpoint_unique v (data.index.symm arc.source) _ hv
  have hspec:=ownerTreeOutEndpoint_unique v x i (by exact ⟨v,rfl,hi,hrest⟩)
  have hs : arc.source=data.index x :=
    (data.index.apply_symm_apply arc.source).symm.trans (congrArg data.index (hactual.trans hspec.symm))
  exact ⟨arc,(buildStoredAugmentedTreeArcs_members data tables tree index v).2,hs,
    ht.trans (congrArg data.index hy).symm,hk.trans (congrArg AugArcKind.treeOutStep hi.symm)⟩
end SSSP.Outer
