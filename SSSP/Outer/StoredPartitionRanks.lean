import SSSP.Local.PartitionHierarchy
import SSSP.Local.HierarchyRankWitnesses

/-! Compute partition-hierarchy rank arrays from the returned parent/height
arrays and original state arcs. The old ranks are used only to prove acyclicity
of the projection graph; the returned ranks come from stored topological sort. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation
open scoped Classical
namespace PartitionHierarchy
variable {phys : Multigraph} {D : StateGraph phys} (PH : PartitionHierarchy D)

def rankForest : RootedForest PH.K where
  parent := PH.parent
  depth := PH.depth
  depth_root := PH.depth_root
  depth_parent := PH.depth_child

/-- Mathematical ancestry and parent-array ancestry coincide. -/
theorem isAnc_iff_rankForest (a u : Fin PH.K) :
    PH.isAnc a u ↔ PH.rankForest.IsAncestor a u := by
  constructor
  · have hgen : ∀ d (u : Fin PH.K), PH.depth u=d → PH.isAnc a u → PH.rankForest.IsAncestor a u := by
      intro d
      induction d with
      | zero =>
        intro u hd ha
        cases hp : PH.parent u with
        | none =>
          have he := PH.isAnc_root u a hp ha
          subst a
          exact PH.rankForest.isAncestor_refl _
        | some p => have := PH.depth_child u p hp; omega
      | succ d ih =>
        intro u hd ha
        cases hp : PH.parent u with
        | none => have := PH.depth_root u hp; omega
        | some p =>
          rw [PH.isAnc_parent u p hp a] at ha
          rcases ha with rfl | ha
          · exact PH.rankForest.isAncestor_refl _
          · have hdp : PH.depth p=d := by have:=PH.depth_child u p hp;omega
            exact PH.rankForest.isAncestor_trans (ih p hdp ha) (PH.rankForest.isAncestor_parent hp)
    exact hgen _ u rfl
  · have hgen : ∀ d (u : Fin PH.K), PH.depth u=d → PH.rankForest.IsAncestor a u → PH.isAnc a u := by
      intro d
      induction d with
      | zero =>
        intro u hd ha
        have hda : PH.depth a=0 := by have:=ha.1;change PH.depth a≤PH.depth u at this;omega
        have he : a=u := by
          have hh := ha.2
          change PH.rankForest.ancestorAt u (PH.depth a)=a at hh
          rw [hda,←hd] at hh
          change PH.rankForest.ancestorAt u (PH.rankForest.depth u)=a at hh
          rw [PH.rankForest.ancestorAt_depth] at hh
          exact hh.symm
        subst a
        exact PH.isAnc_refl u
      | succ d ih =>
        intro u hd ha
        cases hp : PH.parent u with
        | none => have:=PH.depth_root u hp;omega
        | some p =>
          rw [PH.isAnc_parent u p hp a]
          by_cases he : a=u
          · exact Or.inl he
          · have hdp : PH.depth p=d := by have:=PH.depth_child u p hp;omega
            exact Or.inr (ih p hdp (PH.rankForest.isAncestor_of_parent_ne hp ha he))
    exact hgen _ u rfl

theorem rootOf_eq_rankForest (u : Fin PH.K) : PH.rootOf u=PH.rankForest.rootOf u := by
  have h₁ := (PH.isAnc_iff_rankForest _ _).mp (PH.rootOf_anc u)
  have h₂ := PH.rankForest.isAncestor_rootOf u
  have hd₁ : PH.rankForest.depth (PH.rootOf u)=0 := PH.depth_root _ (PH.rootOf_isRoot u)
  have hd₂ := PH.rankForest.depth_rootOf u
  exact PH.rankForest.isAncestor_of_eq_depth h₁ h₂ (hd₁.trans hd₂.symm)

theorem rankForest_rootOf_of_ancestor {u v : Fin PH.K}
    (hp : PH.parent u=none) (ha : PH.rankForest.IsAncestor u v) : PH.rootOf v=u := by
  rw [PH.rootOf_eq_rankForest]
  have hr : PH.rankForest.rootOf u=u := by
    change PH.rankForest.ancestorAt u 0=u
    have hd := PH.depth_root u hp
    simpa only [rankForest,hd] using PH.rankForest.ancestorAt_depth u
  exact (PH.rankForest.rootOf_eq_of_isAncestor ha).trans hr

/-- A strict rank exists for each projection group. It is proof-only input to
the DAG certificate, not the rank array returned by the implementation. -/
def projectionWitnessRank (u : Fin PH.K) : ℕ :=
  match PH.parent u with
  | none => PH.rootRank u
  | some C => PH.childRank C u

theorem projectionWitnessRank_strict (e : Fin D.M) (record : HierarchyRankRecord D.M PH.K)
    (hrecord : hierarchyRankProjectionSpec PH.rankForest PH.height (fun s => PH.partLeaf (PH.partOf s))
      D.src D.dst D.len e=some record) :
    PH.projectionWitnessRank record.source<PH.projectionWitnessRank record.target := by
  obtain ⟨hps,hpt,hs,ht,hne,_,hweight⟩ := hierarchyRankProjectionSpec_witness PH.rankForest
    PH.height (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len e record hrecord
  change PH.parent record.source=record.group at hps
  change PH.parent record.target=record.group at hpt
  cases hg : record.group with
  | none =>
    have hp₁ := hps.trans hg
    have hp₂ := hpt.trans hg
    have hr₁ := PH.rankForest_rootOf_of_ancestor hp₁ hs
    have hr₂ := PH.rankForest_rootOf_of_ancestor hp₂ ht
    have hneq : PH.rootOf (PH.partLeaf (PH.partOf (D.src e))) ≠
        PH.rootOf (PH.partLeaf (PH.partOf (D.dst e))) := by rw [hr₁,hr₂];exact hne
    have hh := PH.root_acyclic e hneq
    simpa only [projectionWitnessRank,hp₁,hp₂,hr₁,hr₂] using hh
  | some C =>
    have hp₁ := hps.trans hg
    have hp₂ := hpt.trans hg
    have hi : PH.isInternal C=true := by
      rw [PH.isInternal_iff]
      rintro ⟨p,hp⟩
      have hn := PH.partLeaf_is_leaf p record.source
      rw [hp] at hn
      exact hn hp₁
    have hh := PH.light_acyclic C record.source record.target e hi hp₁ hp₂ hne
      ((PH.isAnc_iff_rankForest _ _).mpr hs) ((PH.isAnc_iff_rankForest _ _).mpr ht) (hweight C hg)
    simpa only [projectionWitnessRank,hp₁,hp₂] using hh

theorem rankProjection_isDAG (queries : TreeQueryIndex PH.rankForest) :
    (buildHierarchyRankGraph PH.rankForest queries PH.height
      (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len).val.IsDAG := by
  let graph := (buildHierarchyRankGraph PH.rankForest queries PH.height
    (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len).val
  have hedge : ∀u v,v∈graph.adj u → PH.projectionWitnessRank u<PH.projectionWitnessRank v := by
    intro u v he
    obtain ⟨e,record,hrecord,hs,ht⟩ := (buildHierarchyRankGraph_adj PH.rankForest queries PH.height
      (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len u v).mp he
    rw [←hs,←ht]
    exact PH.projectionWitnessRank_strict e record hrecord
  have hwalk : ∀{u v},(p : graph.Walk u v) → PH.projectionWitnessRank u≤PH.projectionWitnessRank v := by
    intro u v p
    induction p with
    | nil => exact le_refl _
    | cons h p ih => exact (hedge _ _ h).le.trans ih
  intro u p
  cases p with
  | nil => rfl
  | cons h p => exact False.elim ((lt_irrefl _) ((hedge _ _ h).trans_le (hwalk p)))

end PartitionHierarchy
end SSSP.Local

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys}

/-- Materialize a new rank array while preserving the returned hierarchy's
parts, atoms, parent/depth arrays, heights and links. -/
noncomputable def buildStoredPartitionRanks (PH : PartitionHierarchy D) : Comp (PartitionHierarchy D) := by
  let queries := buildTreeQueries PH.rankForest
  let ranks := buildHierarchyRankTable PH.rankForest queries.val PH.height
    (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len (PH.rankProjection_isDAG queries.val)
  let result : PartitionHierarchy D := {
    PH with
    rootRank := ranks.val.val
    childRank := fun _ => ranks.val.val
    root_acyclic := by
      intro e hne
      have hne' : PH.rankForest.rootOf (PH.partLeaf (PH.partOf (D.src e))) ≠
          PH.rankForest.rootOf (PH.partLeaf (PH.partOf (D.dst e))) := by
        simpa only [← PH.rootOf_eq_rankForest] using hne
      have hh := hierarchyRankTable_roots PH.rankForest queries.val PH.height
        (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len (PH.rankProjection_isDAG queries.val) e hne'
      simpa only [← PH.rootOf_eq_rankForest] using hh
    light_acyclic := by
      intro C c₁ c₂ e _hi hp₁ hp₂ hne hs ht hlight
      exact hierarchyRankTable_light PH.rankForest queries.val PH.height
        (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len (PH.rankProjection_isDAG queries.val)
        e C c₁ c₂ hp₁ hp₂ hne ((PH.isAnc_iff_rankForest _ _).mp hs)
          ((PH.isAnc_iff_rankForest _ _).mp ht) hlight }
  exact ⟨result,queries.trace++ranks.trace⟩

@[simp] theorem buildStoredPartitionRanks_numParts (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).val.numParts=PH.numParts := rfl
@[simp] theorem buildStoredPartitionRanks_K (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).val.K=PH.K := rfl
@[simp] theorem buildStoredPartitionRanks_partOf (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).val.partOf=PH.partOf := rfl
@[simp] theorem buildStoredPartitionRanks_isAtom (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).val.isAtom=PH.isAtom := rfl
@[simp] theorem buildStoredPartitionRanks_atom (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).val.atom=PH.atom := rfl
@[simp] theorem buildStoredPartitionRanks_parent (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).val.parent=PH.parent := rfl
@[simp] theorem buildStoredPartitionRanks_height (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).val.height=PH.height := rfl
@[simp] theorem buildStoredPartitionRanks_c0 (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).val.c0=PH.c0 := rfl

/-- The projection graph has at most one retained record per original arc. -/
theorem partitionRankTable_cost (PH : PartitionHierarchy D) (queries : TreeQueryIndex PH.rankForest) :
    (buildHierarchyRankTable PH.rankForest queries PH.height
      (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len (PH.rankProjection_isDAG queries)).cost ≤
      13*PH.K+(50*treeQueryOverhead+39)*D.M+1 := by
  let graph := buildHierarchyRankGraph PH.rankForest queries PH.height
    (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len
  have hg := buildHierarchyRankGraph_cost PH.rankForest queries PH.height
    (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len
  have ht := buildStoredTopoRanks_cost graph.val (PH.rankProjection_isDAG queries)
  have hk : graph.val.k=PH.K := rfl
  have hl : graph.val.l ≤ D.M := by
    change (scanHierarchyRankArcs PH.rankForest queries PH.height
      (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len (List.finRange D.M)).val.length ≤ D.M
    rw [scanHierarchyRankArcs_val]
    simpa only [List.length_finRange] using List.length_filterMap_le
      (hierarchyRankProjectionSpec PH.rankForest PH.height (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len)
      (List.finRange D.M)
  rw [hk] at ht
  have hs : (buildStoredTopoRanks graph.val (PH.rankProjection_isDAG queries)).cost ≤ 12*PH.K+8*D.M+1 :=
    ht.trans (by omega)
  unfold buildHierarchyRankTable
  simp only [Comp.cost,List.length_append]
  change graph.cost+(buildStoredTopoRanks graph.val (PH.rankProjection_isDAG queries)).cost ≤ _
  change graph.cost ≤ PH.K+(50*treeQueryOverhead+31)*D.M at hg
  nlinarith

theorem buildStoredPartitionRanks_cost (PH : PartitionHierarchy D) :
    (buildStoredPartitionRanks PH).cost ≤
      (1100*treeQueryOverhead+13)*(PH.K+1)+(50*treeQueryOverhead+39)*D.M+1 := by
  have hq := buildTreeQueries_cost_le PH.rankForest
  have hr := partitionRankTable_cost PH (buildTreeQueries PH.rankForest).val
  unfold buildStoredPartitionRanks
  simp only [Comp.cost,List.length_append]
  change (buildTreeQueries PH.rankForest).cost+
    (buildHierarchyRankTable PH.rankForest (buildTreeQueries PH.rankForest).val PH.height
      (fun s => PH.partLeaf (PH.partOf s)) D.src D.dst D.len
      (PH.rankProjection_isDAG (buildTreeQueries PH.rankForest).val)).cost ≤ _
  nlinarith

end SSSP.Outer
