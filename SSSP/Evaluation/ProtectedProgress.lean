import SSSP.Evaluation.SlotCorrectness

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Protected targets strictly before a visit boundary have exact emissions. -/
def ProtectedBefore {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (ONH : OrderedNormalizedHierarchy D)
    {hN : 1 ≤ D.N} (st : EvalState ONH hN) (X : Fin ONH.K) (v : ℝ) : Prop :=
  ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
    targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) →
    st.emitted y = targetDist phys H.sources (D.proj y)

/-- Global semantic lifecycle invariant for protected states. -/
structure ProtectedLifecycle {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (ONH : OrderedNormalizedHierarchy D)
    {hN : 1 ≤ D.N} (st : EvalState ONH hN) : Prop where
  emitted_exact : ∀ y, H.Protected y → st.emitted y ≠ ⊤ →
    st.emitted y = targetDist phys H.sources (D.proj y)
  retired_complete : ∀ X, st.status X = .retired → ∀ y,
    H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
    st.emitted y = targetDist phys H.sources (D.proj y)

/-- Once a half-open visit has crossed a sound permanent deadline, its
protected descendants are complete, including targets at deadline equality. -/
theorem protected_complete_after_deadline {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (ONH : OrderedNormalizedHierarchy D)
    {hN : 1 ≤ D.N} (st : EvalState ONH hN) (X : Fin ONH.K) (v : ℝ)
    (cap : WithTop ℝ) (hprogress : ProtectedBefore H ONH st X v)
    (hcap : ∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
      targetDist phys H.sources (D.proj y) ≤ cap)
    (hcovered : cap < (v : WithTop ℝ)) :
    ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
      st.emitted y = targetDist phys H.sources (D.proj y) := by
  intro y hy hanc
  exact hprogress y hy hanc ((hcap y hanc).trans_lt hcovered)

/-- Safe retirement only changes lifecycle status; the completed protected
subtree and all previously retired subtrees remain complete. -/
theorem retire_protected_lifecycle {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (ONH : OrderedNormalizedHierarchy D)
    {hN : 1 ≤ D.N} (st : EvalState ONH hN) (X : Fin ONH.K)
    (hinv : ProtectedLifecycle H ONH st)
    (hcomplete : ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
      st.emitted y = targetDist phys H.sources (D.proj y)) :
    ProtectedLifecycle H ONH {st with status := Function.update st.status X .retired} := by
  refine ⟨hinv.emitted_exact, ?_⟩
  intro Y hY y hy hanc
  by_cases heq : Y = X
  · subst Y; exact hcomplete y hy hanc
  · change Function.update st.status X .retired Y = .retired at hY
    rw [Function.update_of_ne heq] at hY
    exact hinv.retired_complete Y hY y hy hanc

end SSSP.Evaluation
