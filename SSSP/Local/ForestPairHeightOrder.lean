import SSSP.Local.ForestPairBottleneckCertificates

/-! Exact terminal-pair SCC balls force height monotonicity on a complete
branching terminal forest. No attachment-height bound is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

private theorem exists_other_forest_child {k : ℕ} (F : RootedForest k) (p u : Fin k)
    (hp : F.parent u=some p) (branching : 2≤(children F p).length) :
    ∃v,v∈children F p ∧v≠u := by
  by_contra no
  have subset : (children F p).toFinset⊆{u} := by
    intro v hv
    simp only [Finset.mem_singleton]
    by_contra hne
    exact no ⟨v,List.mem_toFinset.mp hv,hne⟩
  have hc := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup (children_nodup F p)] at hc
  simp only [Finset.card_singleton] at hc
  omega

 theorem PairBottleneckSemantics.height_parent {phys : Multigraph} {D : StateGraph phys}
    {k : ℕ} {F : RootedForest k} {height : Fin k→ℝ} {leaf : Fin D.N→Fin k}
    (spec : PairBottleneckSemantics D F height leaf)
    (zero : ∀s,height (leaf s)=0)
    (terminal : ∀s v,F.parent v≠some (leaf s))
    (complete : ∀v,∃s,F.IsAncestor v (leaf s))
    (branching : ∀v,(∀s,leaf s≠v)→2≤(children F v).length)
    (witness : ∀v,(∀s,leaf s≠v)→∃a b,F.lca (leaf a) (leaf b)=some v)
    (parent_positive : ∀u p,F.parent u=some p→0<height p)
    (u p : Fin k) (hp : F.parent u=some p) : height u≤height p := by
  have hpositive := parent_positive u p hp
  by_cases hu : ∃s,leaf s=u
  · obtain ⟨s,rfl⟩ := hu
    rw [zero]
    exact hpositive.le
  have hu : ∀s,leaf s≠u := fun s hs =>hu ⟨s,hs⟩
  obtain ⟨a,b,hab⟩ := witness u hu
  obtain ⟨hua,hub⟩ := F.lca_is_common_ancestor hab
  have hpn : ∀s,leaf s≠p := by
    intro s hs
    exact terminal s u (hs.symm ▸ hp)
  obtain ⟨v,hv,hvu⟩ := exists_other_forest_child F p u hp (branching p hpn)
  have hvp : F.parent v=some p := (mem_children_iff F p v).mp hv
  obtain ⟨c,hc⟩ := complete v
  have hlca : F.lca (leaf c) (leaf a)=some p :=
    lca_of_distinct_children F p v u (leaf c) (leaf a) hvp hp hvu hc hua
  have hlcb : F.lca (leaf c) (leaf b)=some p :=
    lca_of_distinct_children F p v u (leaf c) (leaf b) hvp hp hvu hc hub
  have hqca : forestBottleneckValue F height leaf c a=(height p : WithTop ℝ) := by
    simp only [forestBottleneckValue,hlca]
  have hqcb : forestBottleneckValue F height leaf c b=(height p : WithTop ℝ) := by
    simp only [forestBottleneckValue,hlcb]
  have hself : forestBottleneckValue F height leaf c c≤(height p : WithTop ℝ) := by
    simp only [forestBottleneckValue,F.lca_self,zero]
    exact WithTop.coe_le_coe.mpr hpositive.le
  obtain ⟨P,hbound,hP⟩ := spec.upper_boundary c a (height p) hqca hpositive
  have hca : StateDirSCC D P c a := (hP c hself a).mpr hqca.le
  have hcb : StateDirSCC D P c b := (hP c hself b).mpr hqcb.le
  have hscc : StateDirSCC D P a b := stateDirSCC_trans (stateDirSCC_symm hca) hcb
  have hq := (hP a hqca.le b).mp hscc
  simpa only [forestBottleneckValue,hab,WithTop.coe_le_coe] using hq
end SSSP.Local
