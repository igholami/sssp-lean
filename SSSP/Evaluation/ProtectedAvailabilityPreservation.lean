import SSSP.Evaluation.ProtectedOpening

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- A ready internal suffix remains available after tentative decreases and
correct protected emissions. If its entry emitted, advance to its first
outstanding tight successor using the already-relaxed arcs. -/
theorem availableSuffix_preserved {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st st' : EvalState ONH hN)
    (hf : LabelsFeasible H.sources st')
    (hemit : ∀ x, H.Protected x → st'.emitted x ≠ ⊤ →
      st'.emitted x = targetDist phys H.sources (D.proj x))
    (hrelax : ∀ x (d : ℝ), st'.emitted x = (d : WithTop ℝ) →
      ∀ e ∈ D.outAdj x, st'.emitted (D.dst e) ≠ ⊤ ∨
        st'.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ))
    (htent : ∀ x, st'.tent x ≤ st.tent x)
    {X : Fin ONH.K} {y : Fin D.N} (A : AvailableSuffix H st X y)
    (htop : st'.emitted y = ⊤) : Nonempty (AvailableSuffix H st' X y) := by
  apply availableSuffix_of_posted H st' hf hemit hrelax X A.suffix A.witness A.prefixWalk
    A.length_eq A.inside htop
  by_cases hem : st'.emitted A.entry = ⊤
  · right
    calc st'.tent A.entry ≤ st.tent A.entry := htent A.entry
      _ = targetDist phys H.sources (D.proj A.entry) := A.ready
      _ = ((A.witness.startVal + A.prefixWalk.len : ℝ) : WithTop ℝ) := A.entry_tight.symm
  · exact Or.inl hem

end SSSP.Evaluation
