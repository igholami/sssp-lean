import SSSP.Local.StoredForestHierarchy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

structure ForestRankCertificate {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k) : Prop where
  terminal_descendant : ∀u,∃s,F.IsAncestor u (leaf s)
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

namespace ForestRankCertificate
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ}
  {F : RootedForest k} {height : Fin k → ℝ} {leaf : Fin D.N → Fin k}
  (certificate : ForestRankCertificate D F height leaf)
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

end ForestRankCertificate

end SSSP.Local
