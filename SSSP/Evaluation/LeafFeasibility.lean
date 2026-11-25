import SSSP.Evaluation.SlotCorrectness

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem decreaseLeaf_status_eq {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (y : Fin D.N) (v : WithTop ℝ) (st : EvalState ONH hN) :
    (decreaseLeaf y v st).val.status = st.status := by
  unfold decreaseLeaf
  simp only [Comp.bind_val', Comp.emit_val]
  cases st.emitted y <;> rfl

theorem relaxOutAdj_status_eq {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (d : ℝ) (es : List (Fin D.M)) (st : EvalState ONH hN) :
    (relaxOutAdj d es st).val.status = st.status := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [relaxOutAdj, Comp.bind_val', Comp.realAdd_val]
    exact (ih _).trans (decreaseLeaf_status_eq _ _ _)

/-- The complete semantic invariant survives a leaf visit, including all live deadlines. -/
theorem visitNode_leaf_feas {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {st : EvalState ONH hN}
    (hf : FeasInv ONH sources st) (aux : EvalAux ONH)
    (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
    (hs : st.status X = .unopened) (hl : ONH.isInternal X = false) :
    FeasInv ONH sources (visitNode aux (fuel + 1) X u v cap parentB st).val := by
  have labels := visitNode_leaf_labelsFeasible ⟨hf.tent_feas, hf.emit_feas⟩
    aux fuel X u v cap parentB hs hl
  refine ⟨labels.1, labels.2, ?_⟩
  simp only [visitNode, Comp.bind_val', Comp.emit_val, hs, hl, Bool.false_eq_true,
    ↓reduceIte]
  cases hd : (checkDue u v cap (st.tent (ONH.rep X))).val with
  | none => exact hf.live_expiry_feas
  | some d =>
    simp only [Comp.bind_val', Comp.emitN_val]
    intro Y lo expiry pieces hstatus y hy
    rw [relaxOutAdj_status_eq] at hstatus
    change Function.update st.status X .retired Y = .live lo expiry pieces at hstatus
    by_cases hYX : Y = X
    · subst Y
      rw [Function.update_self] at hstatus
      cases hstatus
    · rw [Function.update_of_ne hYX] at hstatus
      exact hf.live_expiry_feas Y lo expiry pieces hstatus y hy

end SSSP.Evaluation
