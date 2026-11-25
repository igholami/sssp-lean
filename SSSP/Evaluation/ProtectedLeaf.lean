import SSSP.Evaluation.ProtectedAvailability
import SSSP.Evaluation.LeafFeasibility

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- At a leaf an available internal tight suffix is already an exact pending
label at that leaf: there is no other state inside its hierarchy interval. -/
theorem ready_suffix_leaf_exact {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (y : Fin D.N)
    (r : ReadyTightSuffix H st (ONH.leaf y) y) :
    st.emitted y = ⊤ ∧ st.tent y = targetDist phys H.sources (D.proj y) := by
  have he : r.entry = y := eq_of_isAncestor_leaf ONH
    (StateGraph.Walk.staysIn_start r.suffix r.inside)
  exact ⟨he ▸ r.un_emitted, he ▸ r.ready⟩

/-- The protected-prefix induction closes at a due leaf with an available
internal suffix, using the actual recursive evaluator's leaf branch. -/
theorem visitNode_protected_leaf_exact {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (aux : EvalAux ONH) (fuel : ℕ) (y : Fin D.N)
    (r : ReadyTightSuffix H st (ONH.leaf y) y)
    (u v d : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
    (hs : st.status (ONH.leaf y) = .unopened)
    (hd : targetDist phys H.sources (D.proj y) = (d : WithTop ℝ))
    (hu : u ≤ d) (hv : d < v) (hc : (d : WithTop ℝ) ≤ cap) :
    (visitNode aux (fuel + 1) (ONH.leaf y) u v cap parentB st).val.emitted y =
      targetDist phys H.sources (D.proj y) := by
  have ht := (ready_suffix_leaf_exact H st y r).2.trans hd
  have h := visitNode_leaf_emitted st aux fuel (ONH.leaf y) u v d cap parentB hs
    (isInternal_leaf_false ONH y) (by simpa only [ONH.rep_leaf] using ht) hu hv hc
  simpa only [ONH.rep_leaf, hd] using h

end SSSP.Evaluation
