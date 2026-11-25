import SSSP.Evaluation.ProtectedOpening
import SSSP.Evaluation.ProtectedProgress
import SSSP.Evaluation.RunAvailability

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- A skipped valid interval minimum leaves no unresolved protected arrival
before the visit's right endpoint. -/
theorem protected_before_of_no_due_minimum
    {phys : Multigraph} {D : StateGraph phys} (H : SeededOrderedHierarchy D)
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (X : Fin ONH.K) (u v : ℝ) (cap key : WithTop ℝ)
    (hlife : ProtectedLifecycle H ONH st)
    (havailable : ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
      targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) → st.emitted y = ⊤ →
      Nonempty (AvailableSuffix H st X y))
    (hcap : ∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
      targetDist phys H.sources (D.proj y) ≤ cap)
    (hmin : ∀ z, ONH.forest.IsAncestor X (ONH.leaf z) → key ≤ st.tent z)
    (hlower : (u : WithTop ℝ) ≤ key)
    (hskip : (checkDue u v cap key).val = none) :
    ProtectedBefore H ONH st X v := by
  intro y hp hy hytime
  by_cases htop : st.emitted y = ⊤
  · obtain ⟨A⟩ := havailable y hp hy hytime htop
    have hentry := StateGraph.Walk.staysIn_start A.suffix A.inside
    have hminy : key ≤ targetDist phys H.sources (D.proj y) := by
      apply ((hmin A.entry hentry).trans_eq A.ready).trans
      rw [← A.entry_tight, ← A.witness.tight, A.length_eq]
      exact WithTop.coe_le_coe.mpr (by linarith [A.suffix.len_nonneg])
    obtain ⟨w⟩ := hp
    let d := w.startVal + w.walk.len
    have hyd : targetDist phys H.sources (D.proj y) = (d : WithTop ℝ) := w.tight.symm
    obtain ⟨a, ha⟩ := checkDue_of_frontier_bound u v d cap key hlower
      (by rw [← hyd]; exact hminy)
      (by rw [hyd] at hytime; exact WithTop.coe_lt_coe.mp hytime)
      (by rw [← hyd]; exact hcap y hy)
    rw [hskip] at ha
    cases ha
  · exact hlife.emitted_exact y hp htop

end SSSP.Evaluation
