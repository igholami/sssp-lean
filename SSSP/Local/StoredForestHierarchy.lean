import SSSP.Local.ComputedPhysicalLinks
import SSSP.Evaluation.Normalization
import SSSP.Local.HierarchyRankWitnesses
import SSSP.Primitives.ForestInternalFlags
import SSSP.Primitives.GroupedSCCPartitionDAG

/-! Assemble an ordered hierarchy from an actually returned terminal-pruned
forest and state graph. SCC and bounded-walk certificates are proof only.
Flags, tree queries, projection records, topological ranks and physical link
records are produced by their implementations and all traces are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

structure ForestHierarchyCertificate {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k) : Prop where
  leaf_injective : Function.Injective leaf
  leaf_is_leaf : ∀s u,F.parent u≠some (leaf s)
  terminal_descendant : ∀u,∃s,F.IsAncestor u (leaf s)
  nonterminal_degree : ∀u,(∀s,leaf s≠u) →
    2≤(Finset.univ.filter fun c => F.parent c=some u).card
  height_positive : ∀u,(∀s,leaf s≠u) → 0<height u
  height_parent : ∀u p,F.parent u=some p → height u≤height p
  global_scc : ∀s t,F.sameComponent (leaf s) (leaf t) ↔ StateDirSCC D (fun _ => True) s t
  same_child_scc : ∀c C,F.parent c=some C → ∀s t,
    F.IsAncestor c (leaf s) → F.IsAncestor c (leaf t) →
      StateDirSCC D (fun e => D.len e<height C) s t
  distinct_children_not_scc : ∀C c₁ c₂,F.parent c₁=some C → F.parent c₂=some C → c₁≠c₂ →
    ∀s t,F.IsAncestor c₁ (leaf s) → F.IsAncestor c₂ (leaf t) →
      ¬StateDirSCC D (fun e => D.len e<height C) s t
  node_component : ∀C,(∀s,leaf s≠C) → ∃P : Fin D.M → Prop,
    (∀e,P e → D.len e≤2*height C) ∧
    ∀s,F.IsAncestor C (leaf s) → ∀t,StateDirSCC D P s t ↔ F.IsAncestor C (leaf t)

/-- Compatibility bridge for the stronger exact-child-SCC interface. -/
theorem forestChildSCCPartition_of_exact {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (hexact : ∀c C,F.parent c=some C → ∀s,F.IsAncestor c (leaf s) → ∀t,
      StateDirSCC D (fun e => D.len e<height C) s t ↔ F.IsAncestor c (leaf t)) :
    (∀c C,F.parent c=some C → ∀s t,F.IsAncestor c (leaf s) → F.IsAncestor c (leaf t) →
      StateDirSCC D (fun e => D.len e<height C) s t) ∧
    (∀C c₁ c₂,F.parent c₁=some C → F.parent c₂=some C → c₁≠c₂ →
      ∀s t,F.IsAncestor c₁ (leaf s) → F.IsAncestor c₂ (leaf t) →
        ¬StateDirSCC D (fun e => D.len e<height C) s t) := by
  constructor
  · intro c C hp s t hs ht
    exact (hexact c C hp s hs t).mpr ht
  · intro C c₁ c₂ hp₁ hp₂ hne s t hs ht hSCC
    have hc := (hexact c₁ C hp₁ s hs t).mp hSCC
    exact hne (F.isAncestor_of_eq_depth hc ht ((F.depth_parent c₁ C hp₁).trans (F.depth_parent c₂ C hp₂).symm))

namespace ForestHierarchyCertificate
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ}
  {F : RootedForest k} {height : Fin k → ℝ} {leaf : Fin D.N → Fin k}
  (certificate : ForestHierarchyCertificate D F height leaf)
include certificate

theorem rankGraph_isDAG (queries : TreeQueryIndex F) :
    (buildHierarchyRankGraph F queries height leaf D.src D.dst D.len).val.IsDAG := by
  let reach : Option (Fin k) → Fin D.N → Fin D.N → Prop := fun group s t =>
    match group with
    | none => StateDirReach D (fun _ => True) s t
    | some C => StateDirReach D (fun e => D.len e<height C) s t
  have htrans : ∀g s t u,reach g s t → reach g t u → reach g s u := by
    intro g s t u hs ht
    cases g <;> exact stateDirReach_trans hs ht
  have hinside : ∀u s t,F.IsAncestor u (leaf s) → F.IsAncestor u (leaf t) → reach (F.parent u) s t := by
    intro u s t hs ht
    cases hp : F.parent u with
    | none =>
      have hsame : F.sameComponent (leaf s) (leaf t) :=
        (F.rootOf_eq_of_isAncestor hs).trans (F.rootOf_eq_of_isAncestor ht).symm
      exact (certificate.global_scc s t).mp hsame |>.1
    | some C => exact (certificate.same_child_scc u C hp s t hs ht).1
  have hseparate : ∀u v,u≠v → F.parent u=F.parent v → ∀s t,
      F.IsAncestor u (leaf s) → F.IsAncestor v (leaf t) →
      ¬(reach (F.parent u) s t ∧ reach (F.parent u) t s) := by
    intro u v hne hgroup s t hs ht hboth
    cases hp : F.parent u with
    | none =>
      have hvp : F.parent v=none := hgroup.symm.trans hp
      have hSCC : StateDirSCC D (fun _ => True) s t := by simpa only [reach,hp,StateDirSCC] using hboth
      have hsame := (certificate.global_scc s t).mpr hSCC
      have hu : F.rootOf u=u := by
        change F.ancestorAt u 0=u
        simpa only [F.depth_root u hp] using F.ancestorAt_depth u
      have hv : F.rootOf v=v := by
        change F.ancestorAt v 0=v
        simpa only [F.depth_root v hvp] using F.ancestorAt_depth v
      have hsu : F.rootOf (leaf s)=u := (F.rootOf_eq_of_isAncestor hs).trans hu
      have htv : F.rootOf (leaf t)=v := (F.rootOf_eq_of_isAncestor ht).trans hv
      exact hne (hsu.symm.trans (hsame.trans htv))
    | some C =>
      have hvp : F.parent v=some C := hgroup.symm.trans hp
      have hSCC : StateDirSCC D (fun e => D.len e<height C) s t := by
        simpa only [reach,hp,StateDirSCC] using hboth
      exact certificate.distinct_children_not_scc C u v hp hvp hne s t hs ht hSCC
  apply Digraph.isDAG_of_grouped_scc_partition _ F.parent reach htrans
    (fun u s => F.IsAncestor u (leaf s)) hinside hseparate
  intro u v he
  obtain ⟨e,record,hrecord,hs,ht⟩ := (buildHierarchyRankGraph_adj F queries height leaf D.src D.dst D.len u v).mp he
  obtain ⟨hpu,hpv,hsource,htarget,hne,_,hweight⟩ :=
    hierarchyRankProjectionSpec_witness F height leaf D.src D.dst D.len e record hrecord
  rw [hs] at hpu hsource hne
  rw [ht] at hpv htarget hne
  refine ⟨hne,hpu.trans hpv.symm,D.src e,D.dst e,hsource,htarget,?_⟩
  cases hp : F.parent u with
  | none => exact ⟨.cons e rfl rfl (.nil _),True.intro,True.intro⟩
  | some C =>
    exact ⟨.cons e rfl rfl (.nil _),hweight C (hpu.symm.trans hp),True.intro⟩

theorem physical_children_connected (C : Fin k) (hnative : ∀s,leaf s≠C)
    (c₁ c₂ : Fin k) (hp₁ : F.parent c₁=some C) (hp₂ : F.parent c₂=some C) :
    Relation.ReflTransGen (physicalChildStep F leaf (buildPhysicalArcLinks D).val C (2*height C)) c₁ c₂ := by
  obtain ⟨P,hbound,hcomponent⟩ := certificate.node_component C hnative
  apply physicalArcLinks_children_connected D F leaf C P (2*height C) hbound hcomponent ?_ ?_ c₁ c₂ hp₁ hp₂
  · intro s hs
    have hd : F.depth C+1≤F.depth (leaf s) := by
      have hh := hs.1
      have hne : F.depth C≠F.depth (leaf s) := fun he =>
        hnative s (F.isAncestor_of_eq_depth hs (F.isAncestor_refl _) he).symm
      omega
    exact ⟨F.ancestorAt (leaf s) (F.depth C+1),parent_splitting_child F C _ hs hd,F.isAncestor_ancestorAt hd⟩
  · intro c _
    exact certificate.terminal_descendant c

end ForestHierarchyCertificate

/-- Read all rank and physical-link data from the supplied forest and graph. -/
noncomputable def buildOrderedHierarchyFromForest {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) : Comp (OrderedHierarchy D) :=
  Comp.bind (buildForestInternalFlags leaf) fun internal =>
  Comp.bind (buildTreeQueries F) fun queries =>
  Comp.bind (buildHierarchyRankTable F queries height leaf D.src D.dst D.len (certificate.rankGraph_isDAG queries)) fun ranks =>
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
    have hinternal : ∀C,internal.val C=true → ∀s,leaf s≠C := fun C h => (internal.property C).mp h
    exact Comp.pure {
      K := k
      parent := F.parent
      depth := F.depth
      depth_root := F.depth_root
      depth_child := F.depth_parent
      leaf := leaf
      leaf_inj := certificate.leaf_injective
      leaf_is_leaf := certificate.leaf_is_leaf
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
      c0_ge_one := by norm_num
      links := links
      rootRank := ranks.val
      childRank := fun _ => ranks.val
      isAnc := F.IsAncestor
      isAnc_refl := F.isAncestor_refl
      isAnc_parent := hanc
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
        have h := certificate.physical_children_connected C (hinternal C hi) c₁ c₂ hp₁ hp₂
        exact Relation.ReflTransGen.mono (fun a b hab => by
          simpa only [physicalChildStep,hlinks] using hab) c₁ c₂ h }

@[simp] theorem buildOrderedHierarchyFromForest_K {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) :
    (buildOrderedHierarchyFromForest D F height leaf certificate).val.K=k := rfl
@[simp] theorem buildOrderedHierarchyFromForest_parent {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) :
    (buildOrderedHierarchyFromForest D F height leaf certificate).val.parent=F.parent := rfl
@[simp] theorem buildOrderedHierarchyFromForest_leaf {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) :
    (buildOrderedHierarchyFromForest D F height leaf certificate).val.leaf=leaf := rfl
@[simp] theorem buildOrderedHierarchyFromForest_height {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) :
    (buildOrderedHierarchyFromForest D F height leaf certificate).val.height=height := rfl
@[simp] theorem buildOrderedHierarchyFromForest_c0 {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) :
    (buildOrderedHierarchyFromForest D F height leaf certificate).val.c0=2 := rfl

theorem buildOrderedHierarchyFromForest_isAnc_root {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) (r a : Fin k)
    (hr : (buildOrderedHierarchyFromForest D F height leaf certificate).val.parent r=none)
    (ha : (buildOrderedHierarchyFromForest D F height leaf certificate).val.isAnc a r) : a=r := by
  change F.parent r=none at hr
  change F.IsAncestor a r at ha
  have hdr := F.depth_root r hr
  have hda : F.depth a=0 := by have := ha.1;omega
  exact F.isAncestor_of_eq_depth ha (F.isAncestor_refl r) (hda.trans hdr.symm)

theorem forestHierarchyRankTable_cost {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) (queries : TreeQueryIndex F) :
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

theorem buildOrderedHierarchyFromForest_cost {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) :
    (buildOrderedHierarchyFromForest D F height leaf certificate).cost≤
      1100*treeQueryOverhead*(k+1)+17*k+2*D.N+(50*treeQueryOverhead+45)*D.M+1 := by
  have hi := buildForestInternalFlags_cost leaf
  have hq := buildTreeQueries_cost_le F
  have hr := forestHierarchyRankTable_cost D F height leaf certificate (buildTreeQueries F).val
  have hl := buildPhysicalArcLinks_cost D
  unfold buildOrderedHierarchyFromForest
  simp only [Comp.bind_cost',Comp.bindWith_cost,Comp.pure_cost,Nat.add_zero]
  nlinarith

/-- The shape hypotheses imply the usual pruned-forest node bound, so the
actual assembly work is linear in the state graph size. -/
theorem buildOrderedHierarchyFromForest_cost_le {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) :
    (buildOrderedHierarchyFromForest D F height leaf certificate).cost≤70000*(D.N+D.M+1) := by
  have hc := buildOrderedHierarchyFromForest_cost D F height leaf certificate
  have hk := (buildOrderedHierarchyFromForest D F height leaf certificate).val.K_le_two_mul_N
  simp only [buildOrderedHierarchyFromForest_K] at hk
  norm_num [treeQueryOverhead] at hc
  nlinarith

end SSSP.Local
