import SSSP.Evaluation.VisitNodeSemantics
import SSSP.Evaluation.LoggedProjection
import SSSP.Evaluation.LoggedInvariant
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem visitNodeLogged_feas {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (sources : List (Fin phys.n × ℝ))
    (aux : EvalAux ONH) (env : ClipEnv ONH) :
    ∀ (hRem : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
      (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
      (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
      ONH.K - ONH.forest.depth X ≤ hRem →
      u < v →
      StructInv ONH cuts st onStack →
      GhostInv ONH st ghost onStack →
      ¬ onStack X →
      (∀ A, ONH.forest.IsAncestor A X → A ≠ X → onStack A) →
      (∀ A, ONH.forest.IsAncestor A X → A ≠ X → st.status A ≠ .unopened) →
      (∀ w, ONH.forest.IsAncestor X w → w ≠ X → ¬ onStack w) →
      (∀ w cPt, ONH.forest.IsAncestor X w → ghost.clipPt w = some cPt →
        ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo) →
      CleanBefore st X u →
      ValidWindow env v cap parentB →
      (∀ sl ex ps, st.status X = .live sl ex ps →
        ParentAlign ONH X sl ex parentB ∧ (ghost.clipPt X).getD sl = u ∧ (u : WithTop ℝ) ≤ cap) →
      (st.status X = .unopened → ExactInterval D.N cuts (ONH.leafLo X) (ONH.leafHi X)) →
      FeasInv ONH sources st →
      FeasInv ONH sources (visitNodeLogged aux hRem X u v cap parentB (st, [])).val.1 := by
  intro hRem X u v cap parentB cuts st ghost onStack _ hrem huv hinv hg hnot hstack_anc hanc_not_unop
    hstack_strict hclip_sub hclean hw hlive_pre hopen_ex hf
  rw [visitNodeLogged_projection]
  exact visitNode_feas sources aux env hRem X u v cap parentB cuts st ghost onStack
    hrem huv hinv hg hnot hstack_anc hanc_not_unop hstack_strict hclip_sub hclean hw hlive_pre hopen_ex hf

/-- Event labels inherit the physical feasibility of the emitted array, with
no full-array rescan in the runtime consumer. -/
theorem emissionTraceInv_events_feasible {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {st : EvalState ONH hN} {events : EmissionLog D}
    (hf : FeasInv ONH sources st) (hi : EmissionTraceInv st events) :
    ∀ x d, (x,d) ∈ events → targetDist phys sources (D.proj x) ≤ (d : WithTop ℝ) := by
  intro x d hmem
  rw [← hi.consistent x d hmem]
  exact hf.emit_feas x

/-- A structurally valid evaluator starts a fresh incremental log with every
already-emitted leaf marked permanently closed. -/
theorem structInv_emissionTraceInv_nil {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {cuts : Finset ℕ} {st : EvalState ONH hN} {onStack : Fin ONH.K → Prop}
    (hs : StructInv ONH cuts st onStack) : EmissionTraceInv st [] := by
  constructor
  · intro x hx
    rw [(hs.emit_iff_leaf_ret x).mp hx]
    intro h
    cases h
  · intro x d h
    cases h
  · exact List.nodup_nil

end SSSP.Evaluation
