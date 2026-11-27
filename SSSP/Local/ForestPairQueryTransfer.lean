import SSSP.Local.ForestWeightedPairBottleneckCertificates

/-! Graph semantics transport across exact computed terminal queries without
any correspondence between node IDs or reconstruction shapes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

 theorem forestBottleneckValue_eq_top_iff {states k : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin states→Fin k) (s t : Fin states) :
    forestBottleneckValue F height leaf s t=⊤ ↔ ¬F.sameComponent (leaf s) (leaf t) := by
  have h : forestBottleneckValue F height leaf s t=⊤ ↔ F.lca (leaf s) (leaf t)=none := by
    cases hc : F.lca (leaf s) (leaf t) <;> simp [forestBottleneckValue,hc]
  exact h.trans (F.lca_eq_none_iff _ _)

 theorem WeightedPairBottleneckSemantics.transfer_queries {phys : Multigraph} {D : StateGraph phys}
    {k r : ℕ} {reference : RootedForest r} {referenceHeight : Fin r→ℝ} {referenceLeaf : Fin D.N→Fin r}
    (spec : WeightedPairBottleneckSemantics D reference referenceHeight referenceLeaf)
    (F : RootedForest k) (height : Fin k→ℝ) (leaf : Fin D.N→Fin k)
    (queries : ∀s t,forestBottleneckValue F height leaf s t=
      forestBottleneckValue reference referenceHeight referenceLeaf s t) :
    WeightedPairBottleneckSemantics D F height leaf where
  global_scc := by
    intro s t
    have hc : F.sameComponent (leaf s) (leaf t) ↔ reference.sameComponent (referenceLeaf s) (referenceLeaf t) := by
      rw [←not_iff_not,←forestBottleneckValue_eq_top_iff F height leaf s t,
        ←forestBottleneckValue_eq_top_iff reference referenceHeight referenceLeaf s t,queries s t]
    exact hc.trans (spec.global_scc s t)
  strict_boundary := by
    intro a b H hv hH s t hs ht
    have hvr : forestBottleneckValue reference referenceHeight referenceLeaf a b=(H : WithTop ℝ) :=
      (queries a b).symm.trans hv
    have hsr : forestBottleneckValue reference referenceHeight referenceLeaf a s≤(H : WithTop ℝ) := by
      rw [←queries]
      exact hs
    have htr : forestBottleneckValue reference referenceHeight referenceLeaf a t≤(H : WithTop ℝ) := by
      rw [←queries]
      exact ht
    rw [queries s t]
    exact spec.strict_boundary a b H hvr hH s t hsr htr
  upper_boundary := by
    intro a b H hv hH
    have hvr : forestBottleneckValue reference referenceHeight referenceLeaf a b=(H : WithTop ℝ) :=
      (queries a b).symm.trans hv
    obtain ⟨P,hzero,hdown,hbound,hP⟩ := spec.upper_boundary a b H hvr hH
    refine ⟨P,hzero,hdown,hbound,?_⟩
    intro s hs t
    have hsr : forestBottleneckValue reference referenceHeight referenceLeaf a s≤(H : WithTop ℝ) := by
      rw [←queries]
      exact hs
    rw [queries s t]
    exact hP s hsr t
end SSSP.Local
