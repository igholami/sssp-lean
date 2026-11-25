import SSSP.Evaluation.ProtectedCrossing

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Earlier portions and earlier children supply a ready tight suffix to the
next child in a portion of width at most the parent unit. -/
theorem availableSuffix_child_of_progress
    {phys : Multigraph} {D : StateGraph phys} (H : SeededOrderedHierarchy D)
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (hf : LabelsFeasible H.sources st)
    (hlife : ProtectedLifecycle H ONH st)
    (hrelax : ∀ x (d : ℝ), st.emitted x = (d : WithTop ℝ) →
      ∀ e ∈ D.outAdj x, st.emitted (D.dst e) ≠ ⊤ ∨
        st.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ))
    {X c : Fin ONH.K} (hXI : ONH.isInternal X = true)
    (hpc : ONH.forest.parent c = some X) (u v : ℝ)
    (hwidth : v - u ≤ ONH.nu X)
    (hbefore : ProtectedBefore H ONH st X u)
    (hearlier : ∀ d, ONH.forest.parent d = some X →
      (ONH.childOrder X).idxOf d < (ONH.childOrder X).idxOf c →
      ProtectedBefore H ONH st d v)
    {y : Fin D.N} (A : AvailableSuffix H st X y)
    (hy : ONH.forest.IsAncestor c (ONH.leaf y)) (htop : st.emitted y = ⊤)
    (hytime : targetDist phys H.sources (D.proj y) < (v : WithTop ℝ)) :
    Nonempty (AvailableSuffix H st c y) := by
  apply availableSuffix_child_of_crossings_processed H st hf hlife.emitted_exact
    hrelax A hy htop
  intro a b pre e hs hd post hXa _ hna hstay hlen
  exact tight_crossing_predecessor_processed H st hXI hpc u v hwidth
    hbefore hearlier A hytime a b pre e hs hd post hXa hna hstay hlen

end SSSP.Evaluation
