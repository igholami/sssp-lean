import SSSP.Local.ForestRankCertificate
import SSSP.Local.RecordedForestHeightOrder

/-! Derive hierarchy certificates from actual forest bottleneck correctness.
Threshold/SCC equivalences are graph correctness statements. Child partitions
and bounded node-component membership are proved here from LCA and height order. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

 theorem forest_ancestor_of_common_depth {k : ℕ} (F : RootedForest k) {a b v : Fin k}
    (ha : F.IsAncestor a v) (hb : F.IsAncestor b v) (hd : F.depth a≤F.depth b) :
    F.IsAncestor a b := by
  refine ⟨hd,?_⟩
  rw [←hb.2,F.ancestorAt_ancestorAt hd hb.1]
  exact ha.2

 theorem forestHeight_ancestor_strict {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (hstrict : ∀u p,F.parent u=some p → height u<height p)
    {a v : Fin k} (ha : F.IsAncestor a v) (hne : a≠v) : height v<height a := by
  cases hp : F.parent v with
  | none =>
    have hz := F.depth_root v hp
    exact False.elim (hne (F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) (by have hh:=ha.1;omega)))
  | some p =>
    have hap := F.isAncestor_of_parent_ne hp ha hne
    exact (hstrict v p hp).trans_le (forestHeight_ancestor F height (fun u p hp => (hstrict u p hp).le) a p hap)

 theorem forestBottleneck_le_iff_ancestor {states k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (leaf : Fin states → Fin k) (hstrict : ∀u p,F.parent u=some p → height u<height p)
    (C : Fin k) (s t : Fin states) (hs : F.IsAncestor C (leaf s)) :
    forestBottleneckValue F height leaf s t≤(height C : WithTop ℝ) ↔ F.IsAncestor C (leaf t) := by
  constructor
  · intro h
    cases hlca : F.lca (leaf s) (leaf t) with
    | none => simp only [forestBottleneckValue,hlca] at h;simp at h
    | some L =>
      obtain ⟨hls,hlt⟩ := F.lca_is_common_ancestor hlca
      have hh : height L≤height C := by simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using h
      by_cases hd : F.depth C≤F.depth L
      · exact F.isAncestor_trans (forest_ancestor_of_common_depth F hs hls hd) hlt
      · have hlC : F.IsAncestor L C := forest_ancestor_of_common_depth F hls hs (by omega)
        have hne : L≠C := by intro he;subst L;exact hd le_rfl
        exact False.elim ((not_lt_of_ge hh) (forestHeight_ancestor_strict F height hstrict hlC hne))
  · intro ht
    have hconn := (F.sameComponent_iff_exists_common _ _).mpr ⟨C,hs,ht⟩
    cases hlca : F.lca (leaf s) (leaf t) with
    | none => exact False.elim ((F.lca_eq_none_iff _ _).mp hlca hconn)
    | some L =>
      have hCL := F.lca_isAncestor_of_common hlca hs ht
      have hm := forestHeight_ancestor F height (fun u p hp => (hstrict u p hp).le) C L hCL
      simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using hm

 theorem forestBottleneck_same_child_lt {states k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (leaf : Fin states → Fin k) (hstrict : ∀u p,F.parent u=some p → height u<height p)
    (c C : Fin k) (hp : F.parent c=some C) (s t : Fin states)
    (hs : F.IsAncestor c (leaf s)) (ht : F.IsAncestor c (leaf t)) :
    forestBottleneckValue F height leaf s t<(height C : WithTop ℝ) := by
  have hconn := (F.sameComponent_iff_exists_common _ _).mpr ⟨c,hs,ht⟩
  cases hlca : F.lca (leaf s) (leaf t) with
  | none => exact False.elim ((F.lca_eq_none_iff _ _).mp hlca hconn)
  | some L =>
    have hcL := F.lca_isAncestor_of_common hlca hs ht
    have hm := forestHeight_ancestor F height (fun u p hp => (hstrict u p hp).le) c L hcL
    have hh := hm.trans_lt (hstrict c C hp)
    simpa only [forestBottleneckValue,hlca,WithTop.coe_lt_coe] using hh

 theorem forestRankCertificateOfBottleneck {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k)
    (complete : ∀u,∃s,F.IsAncestor u (leaf s))
    (hstrict : ∀u p,F.parent u=some p → height u<height p)
    (hpositive : ∀u p,F.parent u=some p → 0<height p)
    (global : ∀s t,F.sameComponent (leaf s) (leaf t) ↔ StateDirSCC D (fun _ => True) s t)
    (threshold : ∀C,0<height C → ∀s t,F.IsAncestor C (leaf s) → F.IsAncestor C (leaf t) →
      (forestBottleneckValue F height leaf s t<(height C : WithTop ℝ) ↔
        StateDirSCC D (fun e => D.len e<height C) s t))
    (upper : ∀C,(∀s,leaf s≠C) → ∃P : Fin D.M → Prop,
      (∀e,P e → D.len e≤2*height C) ∧
        ∀s,F.IsAncestor C (leaf s) → ∀t,StateDirSCC D P s t ↔ forestBottleneckValue F height leaf s t≤(height C : WithTop ℝ)) :
    ForestRankCertificate D F height leaf where
  terminal_descendant := complete
  global_scc := global
  same_child_scc := by
    intro c C hp s t hs ht
    exact (threshold C (hpositive c C hp) s t
      (F.isAncestor_trans (F.isAncestor_parent hp) hs) (F.isAncestor_trans (F.isAncestor_parent hp) ht)).mp
      (forestBottleneck_same_child_lt F height leaf hstrict c C hp s t hs ht)
  distinct_children_not_scc := by
    intro C c₁ c₂ hp₁ hp₂ hne s t hs ht hSCC
    have hlca := lca_of_distinct_children F C c₁ c₂ (leaf s) (leaf t) hp₁ hp₂ hne hs ht
    have h := (threshold C (hpositive c₁ C hp₁) s t
      (F.isAncestor_trans (F.isAncestor_parent hp₁) hs) (F.isAncestor_trans (F.isAncestor_parent hp₂) ht)).mpr hSCC
    simpa only [forestBottleneckValue,hlca,lt_self_iff_false] using h
  node_component := by
    intro C hC
    obtain ⟨P,hbound,hP⟩ := upper C hC
    exact ⟨P,hbound,fun s hs t => (hP s hs t).trans (forestBottleneck_le_iff_ancestor F height leaf hstrict C s t hs)⟩

/-- Graph semantics of a concrete weighted forest; no child-partition or
hierarchy-rank conclusion is part of this input specification. -/
structure ForestBottleneckSpec {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ) (leaf : Fin D.N → Fin k) : Prop where
  complete : ∀u,∃s,F.IsAncestor u (leaf s)
  parent_strict : ∀u p,F.parent u=some p → height u<height p
  parent_positive : ∀u p,F.parent u=some p → 0<height p
  global_scc : ∀s t,F.sameComponent (leaf s) (leaf t) ↔ StateDirSCC D (fun _ => True) s t
  threshold_scc : ∀C,0<height C → ∀s t,F.IsAncestor C (leaf s) → F.IsAncestor C (leaf t) →
    (forestBottleneckValue F height leaf s t<(height C : WithTop ℝ) ↔
      StateDirSCC D (fun e => D.len e<height C) s t)
  upper_scc : ∀C,(∀s,leaf s≠C) → ∃P : Fin D.M → Prop,
    (∀e,P e → D.len e≤2*height C) ∧
      ∀s,F.IsAncestor C (leaf s) → ∀t,
        (StateDirSCC D P s t ↔ forestBottleneckValue F height leaf s t≤(height C : WithTop ℝ))

 theorem ForestBottleneckSpec.rank {phys : Multigraph} {D : StateGraph phys}
    {k : ℕ} {F : RootedForest k} {height : Fin k → ℝ} {leaf : Fin D.N → Fin k}
    (spec : ForestBottleneckSpec D F height leaf) : ForestRankCertificate D F height leaf :=
  forestRankCertificateOfBottleneck D F height leaf spec.complete spec.parent_strict spec.parent_positive
    spec.global_scc spec.threshold_scc spec.upper_scc

 theorem ForestBottleneckSpec.hierarchy {phys : Multigraph} {D : StateGraph phys}
    {k : ℕ} {F : RootedForest k} {height : Fin k → ℝ} {leaf : Fin D.N → Fin k}
    (spec : ForestBottleneckSpec D F height leaf)
    (injective : Function.Injective leaf) (terminal : ∀s u,F.parent u≠some (leaf s))
    (degree : ∀u,(∀s,leaf s≠u) → 2≤(Finset.univ.filter fun c => F.parent c=some u).card)
    (positive : ∀u,(∀s,leaf s≠u) → 0<height u) :
    ForestHierarchyCertificate D F height leaf where
  leaf_injective := injective
  leaf_is_leaf := terminal
  terminal_descendant := spec.complete
  nonterminal_degree := degree
  height_positive := positive
  height_parent := fun u p hp => (spec.parent_strict u p hp).le
  global_scc := spec.rank.global_scc
  same_child_scc := spec.rank.same_child_scc
  distinct_children_not_scc := spec.rank.distinct_children_not_scc
  node_component := spec.rank.node_component


end SSSP.Local
