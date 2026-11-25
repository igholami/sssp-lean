import SSSP.Evaluation.SlotCorrectness
import SSSP.Evaluation.TightPathDecomposition

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Relaxing a tight arc from an exactly emitted source makes an un-emitted
destination's tentative label exact. This uses the evaluator's actual relaxation
invariant and feasibility, without assuming any eventual emission theorem. -/
theorem tight_arc_ready {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {cuts : Finset ℕ}
    {st : EvalState ONH hN} {onStack : Fin ONH.K → Prop}
    (hi : StructInv ONH cuts st onStack) (hf : LabelsFeasible sources st)
    (e : Fin D.M) (d : ℝ)
    (hemit : st.emitted (D.src e) = (d : WithTop ℝ))
    (htight : targetDist phys sources (D.proj (D.dst e)) =
      ((d + D.len e : ℝ) : WithTop ℝ)) :
    st.emitted (D.dst e) ≠ ⊤ ∨
      st.tent (D.dst e) = targetDist phys sources (D.proj (D.dst e)) := by
  rcases hi.emit_relaxed (D.src e) d hemit e ((D.outAdj_mem _ _).mpr rfl) with he | ht
  · exact Or.inl he
  · exact Or.inr (le_antisymm (ht.trans_eq htight.symm) (hf.1 _))

/-- The same tight-arc consequence using the full semantic feasibility invariant. -/
theorem tight_arc_ready_of_feasInv {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {cuts : Finset ℕ}
    {st : EvalState ONH hN} {onStack : Fin ONH.K → Prop}
    (hi : StructInv ONH cuts st onStack) (hf : FeasInv ONH sources st)
    (e : Fin D.M) (d : ℝ)
    (hemit : st.emitted (D.src e) = (d : WithTop ℝ))
    (htight : targetDist phys sources (D.proj (D.dst e)) =
      ((d + D.len e : ℝ) : WithTop ℝ)) :
    st.emitted (D.dst e) ≠ ⊤ ∨
      st.tent (D.dst e) = targetDist phys sources (D.proj (D.dst e)) :=
  tight_arc_ready hi ⟨hf.tent_feas, hf.emit_feas⟩ e d hemit htight

end SSSP.Evaluation
