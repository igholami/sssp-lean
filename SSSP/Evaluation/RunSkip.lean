import SSSP.Evaluation.ProtectedRegionFrontier
import SSSP.Evaluation.RunAvailability
import SSSP.Evaluation.ProtectedProgress

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- If the actual run minimum is not due, the run contains no unresolved
protected arrival in this portion. -/
theorem run_protected_complete_of_no_due
    {phys : Multigraph} {D : StateGraph phys} (H : SeededOrderedHierarchy D)
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (hf : LabelsFeasible H.sources st)
    (hlife : ProtectedLifecycle H ONH st)
    (hrelax : ∀ x (d : ℝ), st.emitted x = (d : WithTop ℝ) →
      ∀ e ∈ D.outAdj x, st.emitted (D.dst e) ≠ ⊤ ∨
        st.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ))
    {X : Fin ONH.K} (hXI : ONH.isInternal X = true) (lo hi : ℕ)
    (u v : ℝ) (cap key : WithTop ℝ) (hwidth : v - u ≤ ONH.nu X)
    (hbefore : ProtectedBefore H ONH st X u)
    (hearlier : ∀ d, ONH.forest.parent d = some X →
      (ONH.childOrder X).idxOf d < lo → ProtectedBefore H ONH st d v)
    (havailable : ∀ y, H.Protected y → RunBelow ONH X lo hi y → st.emitted y = ⊤ →
      targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) →
      Nonempty (AvailableSuffix H st X y))
    (hcap : ∀ y, RunBelow ONH X lo hi y → targetDist phys H.sources (D.proj y) ≤ cap)
    (hmin : ∀ f, RunBelow ONH X lo hi f → key ≤ st.tent f)
    (hlower : (u : WithTop ℝ) ≤ key)
    (hskip : (checkDue u v cap key).val = none) :
    ∀ y, H.Protected y → RunBelow ONH X lo hi y →
      targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) →
      st.emitted y = targetDist phys H.sources (D.proj y) := by
  classical
  intro y hp hy hytime
  by_cases htop : st.emitted y = ⊤
  · obtain ⟨A⟩ := havailable y hp hy htop hytime
    obtain ⟨f, hfrun, hfp, hftop, hftight, hftime⟩ :=
      region_ready_frontier_of_crossings_processed H st hf hlife.emitted_exact hrelax
        A (RunBelow ONH X lo hi) hy htop (fun a b pre e hs hd post hXa _ hna hstay hlen =>
          run_crossing_predecessor_processed H st lo hi hXI u v hwidth hbefore hearlier
            A hytime a b pre e hs hd post hXa hna hstay hlen)
    obtain ⟨w⟩ := hp
    let d := w.startVal + w.walk.len
    have hyd : targetDist phys H.sources (D.proj y) = (d : WithTop ℝ) := w.tight.symm
    have hupper : key ≤ (d : WithTop ℝ) := by
      rw [← hyd]
      exact ((hmin f hfrun).trans_eq hftight).trans hftime
    obtain ⟨a, ha⟩ := checkDue_of_frontier_bound u v d cap key hlower hupper
      (by rw [hyd] at hytime; exact WithTop.coe_lt_coe.mp hytime)
      (by rw [← hyd]; exact hcap y hy)
    rw [hskip] at ha
    cases ha
  · exact hlife.emitted_exact y hp htop

end SSSP.Evaluation
