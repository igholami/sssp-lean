import SSSP.Evaluation.ProtectedAvailability

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- A ready suffix retains the exact original witness timestamp at its entry. -/
theorem ReadyTightSuffix.entry_tight {phys : Multigraph} {D : StateGraph phys}
    {H : SeededOrderedHierarchy D} {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {st : EvalState ONH hN} {X : Fin ONH.K} {y : Fin D.N}
    (r : ReadyTightSuffix H st X y) :
    ((r.witness.startVal + r.prefixWalk.len : ℝ) : WithTop ℝ) =
      targetDist phys H.sources (D.proj r.entry) := by
  apply H.prefix_tight r.witness.init_eq r.prefixWalk r.suffix
  rw [StateGraph.Walk.len_append, ← r.length_eq]
  exact r.witness.tight

/-- The ready entry's tight timestamp precedes its target's timestamp. -/
theorem ReadyTightSuffix.entry_time_le {phys : Multigraph} {D : StateGraph phys}
    {H : SeededOrderedHierarchy D} {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {st : EvalState ONH hN} {X : Fin ONH.K} {y : Fin D.N}
    (r : ReadyTightSuffix H st X y) :
    targetDist phys H.sources (D.proj r.entry) ≤
      targetDist phys H.sources (D.proj y) := by
  rw [← r.entry_tight, ← r.witness.tight, r.length_eq]
  apply WithTop.coe_le_coe.mpr
  linarith [r.suffix.len_nonneg]

/-- An unresolved tight arrival cannot precede a node's current interval
minimum when its internal suffix is available. This justifies skipping to the
opening origin without losing a required earlier protected state. -/
theorem opening_minimum_le_protected_target {phys : Multigraph} {D : StateGraph phys}
    {H : SeededOrderedHierarchy D} {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {st : EvalState ONH hN} {X : Fin ONH.K} {y : Fin D.N}
    (r : ReadyTightSuffix H st X y) (d0 : ℝ)
    (hmin : ∀ z, ONH.forest.IsAncestor X (ONH.leaf z) →
      (d0 : WithTop ℝ) ≤ st.tent z) :
    (d0 : WithTop ℝ) ≤ targetDist phys H.sources (D.proj y) := by
  have he := hmin r.entry (StateGraph.Walk.staysIn_start r.suffix r.inside)
  rw [r.ready] at he
  exact he.trans r.entry_time_le

/-- A node whose interval minimum is infinite has no outstanding protected
state if the call's internal tight suffixes are available. This is the semantic
justification for skipping a root without any finite offer. -/
theorem protected_no_pending_of_infinite_minimum {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (X : Fin ONH.K)
    (hminimum : ∀ z, ONH.forest.IsAncestor X (ONH.leaf z) → st.tent z = ⊤)
    (havailable : ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
      st.emitted y = ⊤ → Nonempty (ReadyTightSuffix H st X y)) :
    ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) → st.emitted y ≠ ⊤ := by
  intro y hy hanc hem
  obtain ⟨r⟩ := havailable y hy hanc hem
  have hz := hminimum r.entry (StateGraph.Walk.staysIn_start r.suffix r.inside)
  have htop : targetDist phys H.sources (D.proj r.entry) = ⊤ := r.ready.symm.trans hz
  exact WithTop.coe_ne_top (r.entry_tight.trans htop)

end SSSP.Evaluation
