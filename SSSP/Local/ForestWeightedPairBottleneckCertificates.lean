import SSSP.Local.ForestPairBottleneckCertificates

/-! Retain scalar upper predicates so exact threshold graph realizations can
transport certificates between canonical and computed state arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation

structure WeightedPairBottleneckSemantics {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k→ℝ) (leaf : Fin D.N→Fin k) : Prop where
  global_scc : ∀s t,F.sameComponent (leaf s) (leaf t) ↔ StateDirSCC D (fun _ => True) s t
  strict_boundary : ∀a b (H : ℝ),forestBottleneckValue F height leaf a b=(H : WithTop ℝ) → 0<H →
    ∀s t,forestBottleneckValue F height leaf a s≤(H : WithTop ℝ) →
      forestBottleneckValue F height leaf a t≤(H : WithTop ℝ) →
      (forestBottleneckValue F height leaf s t<(H : WithTop ℝ) ↔
        StateDirSCC D (fun e => D.len e<H) s t)
  upper_boundary : ∀a b (H : ℝ),forestBottleneckValue F height leaf a b=(H : WithTop ℝ) → 0<H →
    ∃P : ℝ→Prop,P 0 ∧ (∀{a c},a≤c → P c → P a) ∧ (∀w,P w → w≤2*H) ∧
      ∀s,forestBottleneckValue F height leaf a s≤(H : WithTop ℝ) → ∀t,
        (StateDirSCC D (fun e => P (D.len e)) s t ↔
          forestBottleneckValue F height leaf s t≤(H : WithTop ℝ))

 theorem WeightedPairBottleneckSemantics.toPair {phys : Multigraph} {D : StateGraph phys}
    {k : ℕ} {F : RootedForest k} {height : Fin k→ℝ} {leaf : Fin D.N→Fin k}
    (spec : WeightedPairBottleneckSemantics D F height leaf) : PairBottleneckSemantics D F height leaf where
  global_scc := spec.global_scc
  strict_boundary := spec.strict_boundary
  upper_boundary := by
    intro a b H hv hH
    obtain ⟨P,hzero,hdown,hbound,hP⟩ := spec.upper_boundary a b H hv hH
    exact ⟨(fun e => P (D.len e)),(fun e he => hbound _ he),hP⟩

 theorem WeightedPairBottleneckSemantics.pullback_states
    {physA physB : Multigraph} {A : StateGraph physA} {B : StateGraph physB}
    {k : ℕ} {F : RootedForest k} {height : Fin k→ℝ} {leaf : Fin B.N→Fin k}
    (spec : WeightedPairBottleneckSemantics B F height leaf)
    (map : Fin A.N→Fin B.N)
    (scc : ∀(P : ℝ→Prop),P 0 → (∀{a c},a≤c → P c → P a) → ∀s t,
      StateDirSCC A (fun e => P (A.len e)) s t ↔ StateDirSCC B (fun e => P (B.len e)) (map s) (map t)) :
    WeightedPairBottleneckSemantics A F height (fun s => leaf (map s)) := by
  refine ⟨?_,?_,?_⟩
  · intro s t
    exact (spec.global_scc (map s) (map t)).trans
      ((scc (fun _ => True) True.intro (by intros;trivial) s t).symm)
  · intro a b H hv hH s t hs ht
    have hc := spec.strict_boundary (map a) (map b) H hv hH (map s) (map t) hs ht
    exact hc.trans ((scc (fun w => w<H) hH (by intro a c hac hc;exact hac.trans_lt hc) s t).symm)
  · intro a b H hv hH
    obtain ⟨P,hzero,hdown,hbound,hP⟩ := spec.upper_boundary (map a) (map b) H hv hH
    refine ⟨P,hzero,hdown,hbound,?_⟩
    intro s hs t
    exact (scc P hzero hdown s t).trans (hP (map s) hs (map t))

end SSSP.Local
