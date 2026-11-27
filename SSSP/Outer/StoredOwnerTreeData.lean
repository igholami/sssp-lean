import SSSP.Local.LocalSmallBranch
import SSSP.Outer.StoredOwnerParentEdges
import SSSP.Local.OwnerConstructionData
import SSSP.Outer.OuterGeodesicLift
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

private theorem ownerSelectedEdge_unique {G : Multigraph} (T : SpanningTree G)
    (x y : Fin G.n) (hxy : x≠y) (e f : Fin G.m)
    (he : e∈T.edges) (hf : f∈T.edges) (hse : G.EdgeStep x y e) (hsf : G.EdgeStep x y f) : e=f := by
  have hne : (Multigraph.Walk.cons e hse (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support,List.nodup_cons,List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have hnf : (Multigraph.Walk.cons f hsf (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support,List.nodup_cons,List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have h1:=treePath_unique T (.cons e hse (.nil y)) hne ⟨he,trivial⟩
  have h2:=treePath_unique T (.cons f hsf (.nil y)) hnf ⟨hf,trivial⟩
  have hh:=congrArg (Multigraph.Walk.edgeList G) (h1.trans h2.symm)
  simpa only [Multigraph.Walk.edgeList,List.cons.injEq,and_true] using hh

private theorem ownerCutEdge_iff {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (e : Fin G.m) (he : e∈T.edges) :
    e∈D.cutEdges ↔D.owner (G.u e)≠D.owner (G.v e) := by
  constructor
  · intro cut equal
    apply T.acyclic e he
    apply reachableIn_mono (E₁:=T.edges\D.cutEdges) _ ((D.owner_eq_iff _ _).mp equal)
    intro f member
    obtain ⟨ht,hc⟩ := Finset.mem_sdiff.mp member
    refine Finset.mem_erase.mpr ⟨?_,ht⟩
    intro eq
    subst f
    exact hc cut
  · intro different
    by_contra retained
    apply different
    exact (D.owner_eq_iff _ _).mpr
      (reachableIn_of_edge (Finset.mem_sdiff.mpr ⟨he,retained⟩) (Or.inl ⟨rfl,rfl⟩))

private theorem ownerCutEdges_eq {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D E : OwnerDecomp G T b) (same : D.owner=E.owner) : D.cutEdges=E.cutEdges := by
  ext e
  by_cases selected : e∈T.edges
  · rw [ownerCutEdge_iff D e selected,ownerCutEdge_iff E e selected,same]
  · constructor
    · intro member;exact False.elim (selected (D.cutEdges_sub member))
    · intro member;exact False.elim (selected (E.cutEdges_sub member))

structure StoredOwnerTreeData {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) where
  parent : Fin G.n→Option (Fin G.n)
  edge : Fin G.n→Option (Fin G.m)
  parent_eq : ∀v,parent v=treeParent T (D.owner v) v
  nonpivot_parent : ∀v (hv : v∉D.A),parent v=some (ownerParent D v hv)
  nonpivot_edge : ∀v (hv : v∉D.A),edge v=some (ownerParentEdge D v hv)
  cuts : List (Fin G.m)
  cuts_nodup : cuts.Nodup
  cuts_spec : cuts.toFinset=D.cutEdges

/-- The only correspondence input is an erased proof that this actual owner
array belongs to this decomposition. Parent and edge IDs are returned arrays. -/
noncomputable def buildStoredOwnerTreeData {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (assignment : OwnerAssignmentData G T b)
    (howner : assignment.owner=D.owner) : Comp (StoredOwnerTreeData D) := by
  let edges:=buildStoredOwnerParentEdges assignment
  have hsubset : ∀e∈assignment.retained,e∈T.edges := by
    intro e he
    have hh : e∈ownerEdgeSet G T (pivotSetA G T b) := by
      rw [←assignment.retained_spec]
      exact List.mem_toFinset.mpr he
    exact Finset.sdiff_subset hh
  have hroot : ∀v,assignment.parent v=none→assignment.owner v=v := by
    intro v hp
    rw [assignment.owner_spec]
    exact ownerOf_self_of_mem_A G T b (assignment.root_pivot v hp)
  have hsame : ∀v p,assignment.parent v=some p→assignment.owner v=assignment.owner p := by
    intro v p hp
    rw [assignment.owner_spec]
    apply (ownerOf_eq_iff_reachable G T b v p).mpr
    obtain ⟨e,he,hstep⟩:=assignment.parent_step v p hp
    apply reachableIn_of_edge (e:=e) _ hstep
    rw [←assignment.retained_spec]
    exact List.mem_toFinset.mpr he
  have hparent : ∀v,assignment.parent v=treeParent T (D.owner v) v := by
    have hh:=ownerSearchParent_eq_treeParent T assignment.parent assignment.owner
      assignment.acyclic.choose hroot (fun v p hp=>by
        obtain ⟨e,he,hs⟩:=assignment.parent_step v p hp
        exact ⟨e,hsubset e he,hs⟩) hsame assignment.acyclic.choose_spec
    simpa only [howner] using hh
  have hp : ∀v (hv : v∉D.A),assignment.parent v=some (ownerParent D v hv):=
    fun v hv=>(hparent v).trans (treeParent_owner_eq_some D hv)
  have he : ∀v (hv : v∉D.A),edges.val.edge v=some (ownerParentEdge D v hv) := by
    intro v hv
    obtain ⟨e,he,hem,hstep⟩:=edges.val.present v (ownerParent D v hv) (hp v hv)
    have hne : v≠ownerParent D v hv := by
      intro heq
      have hh:=assignment.acyclic.choose_spec v (ownerParent D v hv) (hp v hv)
      have hrank:=congrArg assignment.acyclic.choose heq
      exact (not_lt_of_ge hrank.le) hh
    have hc:=ownerParentEdge_spec D hv
    have heq:=ownerSelectedEdge_unique T v (ownerParent D v hv) hne e (ownerParentEdge D v hv)
      (hsubset e hem) (Finset.sdiff_subset hc.1) hstep hc.2.1
    exact he.trans (congrArg some heq)
  let base := mkOwnerDecomp G T b D.hb
  have same : D.owner=base.owner := by
    change D.owner=ownerOf G T b
    exact howner.symm.trans assignment.owner_spec
  have cutsEq : assignment.cutList.toFinset=D.cutEdges := by
    have equality := ownerCutEdges_eq D base same
    change D.cutEdges=cutEdgeSet G T (pivotSetA G T b) at equality
    exact assignment.cutList_spec.trans equality.symm
  let cuts := Comp.emit .arrayRead assignment.cutList
  exact ⟨⟨assignment.parent,edges.val.edge,hparent,hp,he,cuts.val,assignment.cutList_nodup,cutsEq⟩,
    edges.trace++cuts.trace⟩

@[simp] theorem buildStoredOwnerTreeData_cost {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (assignment : OwnerAssignmentData G T b)
    (howner : assignment.owner=D.owner) : (buildStoredOwnerTreeData D assignment howner).cost≤11*G.n := by
  have scan := scanOwnerParentEdges_cost G.toMultigraph assignment.parent assignment.retained
  have cardinal : assignment.retained.length+1≤G.n := by
    have subset : assignment.retained.toFinset.card≤T.edges.card := by
      rw [assignment.retained_spec]
      exact Finset.card_le_card Finset.sdiff_subset
    rw [List.toFinset_card_of_nodup assignment.retained_nodup] at subset
    have treeCard := T.card_edges G.n_pos
    omega
  change ((buildStoredOwnerParentEdges assignment).trace++[Op.arrayRead]).length≤_
  rw [List.length_append]
  change (buildStoredOwnerParentEdges assignment).cost+1≤_
  change (scanOwnerParentEdges G.toMultigraph assignment.parent assignment.retained).cost+1≤_
  omega

/-- The actual public owner construction already retains the identical owner
array in both structures; no additional owner correspondence oracle is needed. -/
theorem constructedOwner_owner_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1≤b) :
    (buildOwnerConstructionData G T b hb).val.assignment.owner=
      (buildOwnerConstructionData G T b hb).val.decomp.owner := rfl

noncomputable def constructStoredOwnerTreeData (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1≤b) : Comp (Σ D : OwnerDecomp G T b,StoredOwnerTreeData D) :=
  Comp.bindWith (buildOwnerConstructionData G T b hb) fun construction hc=>
    have ho : construction.assignment.owner=construction.decomp.owner := by
      rw [hc]
      exact constructedOwner_owner_eq G T b hb
    Comp.bind (buildStoredOwnerTreeData construction.decomp construction.assignment ho) fun data=>
      Comp.pure ⟨construction.decomp,data⟩

 theorem constructStoredOwnerTreeData_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1≤b) : (constructStoredOwnerTreeData G T b hb).cost≤
      (buildOwnerConstructionData G T b hb).cost+11*G.n := by
  unfold constructStoredOwnerTreeData
  rw [Comp.bindWith_cost,Comp.bind_cost']
  simp only [Comp.pure_cost,Nat.add_zero]
  exact Nat.add_le_add_left (buildStoredOwnerTreeData_cost _ _ _) _
end SSSP.Outer
