import SSSP.Local.ForestBottleneckCore

/-! Terminal-pair boundary semantics suffice for every retained node. This
avoids identifying runtime node IDs with mathematical hierarchy classes. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation

structure PairBottleneckSemantics {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k→ℝ) (leaf : Fin D.N→Fin k) : Prop where
  global_scc : ∀s t,F.sameComponent (leaf s) (leaf t) ↔ StateDirSCC D (fun _ => True) s t
  strict_boundary : ∀a b (H : ℝ),forestBottleneckValue F height leaf a b=(H : WithTop ℝ) → 0<H →
    ∀s t,forestBottleneckValue F height leaf a s≤(H : WithTop ℝ) →
      forestBottleneckValue F height leaf a t≤(H : WithTop ℝ) →
      (forestBottleneckValue F height leaf s t<(H : WithTop ℝ) ↔
        StateDirSCC D (fun e => D.len e<H) s t)
  upper_boundary : ∀a b (H : ℝ),forestBottleneckValue F height leaf a b=(H : WithTop ℝ) → 0<H →
    ∃P : Fin D.M→Prop,(∀e,P e → D.len e≤2*H) ∧
      ∀s,forestBottleneckValue F height leaf a s≤(H : WithTop ℝ) → ∀t,
        (StateDirSCC D P s t ↔ forestBottleneckValue F height leaf s t≤(H : WithTop ℝ))

 theorem forestBottleneckSpecOfPairs {phys : Multigraph} {D : StateGraph phys}
    {k : ℕ} (F : RootedForest k) (height : Fin k→ℝ) (leaf : Fin D.N→Fin k)
    (complete : ∀C,∃s,F.IsAncestor C (leaf s))
    (zero : ∀s,height (leaf s)=0)
    (strict : ∀u p,F.parent u=some p → height u<height p)
    (parent_positive : ∀u p,F.parent u=some p → 0<height p)
    (positive : ∀C,(∀s,leaf s≠C) → 0<height C)
    (witness : ∀C,(∀s,leaf s≠C) → ∃a b,F.lca (leaf a) (leaf b)=some C)
    (semantics : PairBottleneckSemantics D F height leaf) :
    ForestBottleneckSpec D F height leaf := by
  have hn : ∀C,0<height C → ∀s,leaf s≠C := by
    intro C hc s he
    have hz := zero s
    rw [he] at hz
    exact (ne_of_gt hc) hz
  have hvalue : ∀a b C,F.lca (leaf a) (leaf b)=some C →
      forestBottleneckValue F height leaf a b=(height C : WithTop ℝ) := by
    intro a b C h
    simp only [forestBottleneckValue,h]
  refine ⟨complete,strict,parent_positive,semantics.global_scc,?_,?_⟩
  · intro C hc s t hs ht
    obtain ⟨a,b,hab⟩ := witness C (hn C hc)
    have ha := (F.lca_is_common_ancestor hab).1
    exact semantics.strict_boundary a b (height C) (hvalue a b C hab) hc s t
      ((forestBottleneck_le_iff_ancestor F height leaf strict C a s ha).mpr hs)
      ((forestBottleneck_le_iff_ancestor F height leaf strict C a t ha).mpr ht)
  · intro C hnonterminal
    obtain ⟨a,b,hab⟩ := witness C hnonterminal
    have ha := (F.lca_is_common_ancestor hab).1
    obtain ⟨P,hbound,hP⟩ := semantics.upper_boundary a b (height C) (hvalue a b C hab) (positive C hnonterminal)
    refine ⟨P,hbound,?_⟩
    intro s hs t
    exact hP s ((forestBottleneck_le_iff_ancestor F height leaf strict C a s ha).mpr hs) t

end SSSP.Local
