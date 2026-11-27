import SSSP.Local.ForestRankCertificate
import SSSP.Local.PartitionAtomData

/-! Actual partition-hierarchy assembly on a forest whose terminals are parts.
State-to-terminal maps may identify every state within one atom. Only part/atom
metadata and erased SCC/walk certificates are supplied; flags, ranks, tree
queries, and physical links are produced by the implemented builders. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

structure PartitionForestCertificate {phys : Multigraph} {D : StateGraph phys}
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k)
    (height : Fin k → ℝ) (partLeaf : Fin data.numParts → Fin k) : Prop
    extends ForestRankCertificate D F height (fun s => partLeaf (data.partOf s)) where
  partLeaf_injective : Function.Injective partLeaf
  partLeaf_is_leaf : ∀p u,F.parent u≠some (partLeaf p)
  nonterminal_degree : ∀u,(∀p,partLeaf p≠u) →
    2≤(Finset.univ.filter fun c => F.parent c=some u).card
  height_positive : ∀u,(∀p,partLeaf p≠u) → 0<height u
  height_parent : ∀u p,F.parent u=some p → height u≤height p
  atom_cutoff_le_parent : ∀p hp par,F.parent (partLeaf p)=some par → data.atomCutoff p hp≤height par

/-- Read all rank and physical-link data from the supplied forest and graph. -/
noncomputable def buildPartitionHierarchyFromForest {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k)
    (certificate : PartitionForestCertificate data F height partLeaf) : Comp (PartitionHierarchy D) :=
  let leaf := fun s => partLeaf (data.partOf s)
  Comp.bind (buildForestInternalFlags partLeaf) fun internal =>
  Comp.bind (buildTreeQueries F) fun queries =>
  Comp.bind (buildHierarchyRankTable F queries height leaf D.src D.dst D.len (certificate.toForestRankCertificate.rankGraph_isDAG queries)) fun ranks =>
  Comp.bindWith (buildPhysicalArcLinks D) fun links hlinks => by
    have hanc : ∀u p,F.parent u=some p → ∀a,F.IsAncestor a u ↔ a=u ∨ F.IsAncestor a p := by
      intro u p hp a
      constructor
      · intro ha
        by_cases he : a=u
        · exact Or.inl he
        · exact Or.inr (F.isAncestor_of_parent_ne hp ha he)
      · rintro (rfl | ha)
        · exact F.isAncestor_refl _
        · exact F.isAncestor_trans ha (F.isAncestor_parent hp)
    have hinternal : ∀C,internal.val C=true → ∀p,partLeaf p≠C := fun C h => (internal.property C).mp h
    exact Comp.pure {
      numParts := data.numParts
      partOf := data.partOf
      partOf_surj := data.partOf_surj
      isAtom := data.isAtom
      singleton_unique := data.singleton_unique
      atomCutoff := data.atomCutoff
      atom := data.atom
      atomEquiv := data.atomEquiv
      atom_proj_eq := data.atom_proj_eq
      atom_internal_arc_ge := data.atom_internal_arc_ge
      atom_edges_sum_le := data.atom_edges_sum_le
      K := k
      parent := F.parent
      depth := F.depth
      depth_root := F.depth_root
      depth_child := F.depth_parent
      partLeaf := partLeaf
      partLeaf_inj := certificate.partLeaf_injective
      partLeaf_is_leaf := certificate.partLeaf_is_leaf
      isInternal := internal.val
      isInternal_iff := by
        intro C
        rw [internal.property C]
        exact ⟨fun hn ⟨s,hs⟩ => hn s hs,fun hn s hs => hn ⟨s,hs⟩⟩
      internal_deg_ge_two := fun C h => certificate.nonterminal_degree C (hinternal C h)
      height := height
      height_pos := fun C h => certificate.height_positive C (hinternal C h)
      height_mono := fun u p _ hp => certificate.height_parent u p hp
      c0 := 2
      c0_ge_two := by norm_num
      links := links
      rootRank := ranks.val
      childRank := fun _ => ranks.val
      isAnc := F.IsAncestor
      isAnc_refl := F.isAncestor_refl
      isAnc_parent := hanc
      isAnc_root := by
        intro r a hr ha
        have hdr := F.depth_root r hr
        have hda : F.depth a=0 := by have := ha.1;omega
        exact F.isAncestor_of_eq_depth ha (F.isAncestor_refl r) (hda.trans hdr.symm)
      rootOf := queries.lcaIndex.compRoot
      rootOf_isRoot := fun v =>by rw [queries.lcaIndex.hcompRoot];exact F.parent_rootOf v
      rootOf_anc := fun v =>by rw [queries.lcaIndex.hcompRoot];exact F.isAncestor_rootOf v
      root_acyclic := by
        intro e hne
        have hn : F.rootOf (leaf (D.src e))≠F.rootOf (leaf (D.dst e)) := by
          simpa only [queries.lcaIndex.hcompRoot] using hne
        simpa only [queries.lcaIndex.hcompRoot] using ranks.property e _
          (hierarchyRankProjectionSpec_roots F height leaf D.src D.dst D.len e hn)
      light_acyclic := fun C c₁ c₂ e _ hp₁ hp₂ hne hs ht hlight => ranks.property e _
        (hierarchyRankProjectionSpec_light F height leaf D.src D.dst D.len e C c₁ c₂ hp₁ hp₂ hne hs ht hlight)
      children_connected := by
        intro C hi c₁ c₂ hp₁ hp₂
        have h := certificate.toForestRankCertificate.physical_children_connected C (fun s => hinternal C hi (data.partOf s)) c₁ c₂ hp₁ hp₂
        exact Relation.ReflTransGen.mono (fun a b hab => by
          simpa only [physicalChildStep,hlinks] using hab) c₁ c₂ h
      atom_cutoff_le_parent := certificate.atom_cutoff_le_parent }

theorem forestPartitionRankTable_cost {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestRankCertificate D F height leaf) (queries : TreeQueryIndex F) :
    (buildHierarchyRankTable F queries height leaf D.src D.dst D.len
      (certificate.rankGraph_isDAG queries)).cost≤13*k+(50*treeQueryOverhead+39)*D.M+1 := by
  let graph := buildHierarchyRankGraph F queries height leaf D.src D.dst D.len
  have hg := buildHierarchyRankGraph_cost F queries height leaf D.src D.dst D.len
  have ht := buildStoredTopoRanks_cost graph.val (certificate.rankGraph_isDAG queries)
  have hk : graph.val.k=k := rfl
  have hl : graph.val.l≤D.M := by
    change (scanHierarchyRankArcs F queries height leaf D.src D.dst D.len (List.finRange D.M)).val.length≤D.M
    rw [scanHierarchyRankArcs_val]
    simpa only [List.length_finRange] using List.length_filterMap_le
      (hierarchyRankProjectionSpec F height leaf D.src D.dst D.len) (List.finRange D.M)
  rw [hk] at ht
  have hs : (buildStoredTopoRanks graph.val (certificate.rankGraph_isDAG queries)).cost≤12*k+8*D.M+1 :=
    ht.trans (by omega)
  unfold buildHierarchyRankTable
  simp only [Comp.cost,List.length_append]
  change graph.cost+(buildStoredTopoRanks graph.val (certificate.rankGraph_isDAG queries)).cost≤_
  change graph.cost≤k+(50*treeQueryOverhead+31)*D.M at hg
  nlinarith


@[simp] theorem buildPartitionHierarchyFromForest_K {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.K=k := rfl

@[simp] theorem buildPartitionHierarchyFromForest_numParts {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.numParts=data.numParts := rfl

@[simp] theorem buildPartitionHierarchyFromForest_parent {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.parent=F.parent := rfl

@[simp] theorem buildPartitionHierarchyFromForest_depth {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.depth=F.depth := rfl

@[simp] theorem buildPartitionHierarchyFromForest_partLeaf {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.partLeaf=partLeaf := rfl

@[simp] theorem buildPartitionHierarchyFromForest_height {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.height=height := rfl

@[simp] theorem buildPartitionHierarchyFromForest_c0 {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.c0=2 := rfl

@[simp] theorem buildPartitionHierarchyFromForest_partOf {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.partOf=data.partOf := rfl

@[simp] theorem buildPartitionHierarchyFromForest_atom {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.atom=data.atom := rfl

theorem buildPartitionHierarchyFromForest_cost {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).cost≤
      1100*treeQueryOverhead*(k+1)+17*k+2*data.numParts+(50*treeQueryOverhead+45)*D.M+1 := by
  have hi := buildForestInternalFlags_cost partLeaf
  have hq := buildTreeQueries_cost_le F
  have hr := forestPartitionRankTable_cost D F height (fun s => partLeaf (data.partOf s))
    certificate.toForestRankCertificate (buildTreeQueries F).val
  have hl := buildPhysicalArcLinks_cost D
  unfold buildPartitionHierarchyFromForest
  simp only [Comp.bind_cost',Comp.bindWith_cost,Comp.pure_cost,Nat.add_zero]
  nlinarith

theorem buildPartitionHierarchyFromForest_cost_le {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (partLeaf : Fin data.numParts → Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).cost≤70000*(D.N+D.M+1) := by
  have hc := buildPartitionHierarchyFromForest_cost D data F height partLeaf certificate
  have hk := (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.K_le_two_mul_numParts
  simp only [buildPartitionHierarchyFromForest_K,buildPartitionHierarchyFromForest_numParts] at hk
  have hp : data.numParts≤D.N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective data.partOf data.partOf_surj
  norm_num [treeQueryOverhead] at hc
  nlinarith

end SSSP.Local
