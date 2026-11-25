import SSSP.Evaluation.SemanticContracts
import SSSP.Evaluation.ProtectedProgress
import SSSP.Evaluation.ProtectedAvailability
import SSSP.Evaluation.RunAvailability
import SSSP.Evaluation.PortionTopology

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

def VisitChildProtectedSpec {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (H : SeededOrderedHierarchy D) (env : ClipEnv ONH) (X : Fin ONH.K)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN)) : Prop :=
  ∀ (c : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (bX : ℝ)
    (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
    (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
    ONH.forest.parent c = some X →
    u < v →
    StructInv ONH cuts st onStack →
    GhostInv ONH st ghost onStack →
    ¬ onStack c →
    (∀ A, ONH.forest.IsAncestor A c → A ≠ c → onStack A) →
    (∀ A, ONH.forest.IsAncestor A c → A ≠ c → st.status A ≠ .unopened) →
    (∀ w, ONH.forest.IsAncestor c w → w ≠ c → ¬ onStack w) →
    (∀ w cPt, ONH.forest.IsAncestor c w → ghost.clipPt w = some cPt →
      ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo) →
    CleanBefore st c u →
    ValidWindow env v cap (some bX) →
    (∀ sl ex ps, st.status c = .live sl ex ps →
      ParentAlign ONH c sl ex (some bX) ∧ (ghost.clipPt c).getD sl = u ∧ (u : WithTop ℝ) ≤ cap) →
    (st.status c = .unopened → ExactInterval D.N cuts (ONH.leafLo c) (ONH.leafHi c)) →
    FeasInv ONH H.sources st →
    ProtectedLifecycle H ONH st →
    ProtectedBefore H ONH st c u →
    (∀ y, H.Protected y → ONH.forest.IsAncestor c (ONH.leaf y) →
      targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) → st.emitted y = ⊤ →
      Nonempty (AvailableSuffix H st c y)) →
    (∀ y, ONH.forest.IsAncestor c (ONH.leaf y) →
      targetDist phys H.sources (D.proj y) ≤ cap) →
    ProtectedLifecycle H ONH (visitChild c u v cap (some bX) st).val ∧
    ProtectedBefore H ONH (visitChild c u v cap (some bX) st).val c v


/-- Completed pieces of a zipper cursor have resolved all protected arrivals
strictly before the current portion's right endpoint. -/
def ProtectedDone {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (ONH : OrderedNormalizedHierarchy D)
    {hN : 1 ≤ D.N} (st : EvalState ONH hN) (X : Fin ONH.K) (v : ℝ)
    (doneRev : List (EvalPiece ONH.K)) : Prop :=
  ∀ q ∈ doneRev, match q with
  | .reg c => ProtectedBefore H ONH st c v
  | .unreg lo hi => ∀ y, H.Protected y → RunBelow ONH X lo hi y →
      targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) →
      st.emitted y = targetDist phys H.sources (D.proj y)

/-- Exact protected emissions survive the evaluator's permanent-emission
property, stated in the real-valued form used by the structural master specs. -/
theorem protected_emission_preserved {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st st' : EvalState ONH hN)
    (hperm : ∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → st'.emitted y = (d : WithTop ℝ))
    {y : Fin D.N} (hy : H.Protected y)
    (heq : st.emitted y = targetDist phys H.sources (D.proj y)) :
    st'.emitted y = targetDist phys H.sources (D.proj y) := by
  obtain ⟨w⟩ := hy
  exact (hperm y (w.startVal + w.walk.len) (heq.trans w.tight.symm)).trans w.tight

/-- Earlier protected portions remain resolved after permanent emissions. -/
theorem protectedBefore_preserved {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st st' : EvalState ONH hN)
    (hperm : ∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → st'.emitted y = (d : WithTop ℝ))
    {X : Fin ONH.K} {v : ℝ} (hbefore : ProtectedBefore H ONH st X v) :
    ProtectedBefore H ONH st' X v := by
  intro y hy hanc htime
  exact protected_emission_preserved H st st' hperm hy (hbefore y hy hanc htime)

/-- Cursor progress survives every later state change that preserves emissions. -/
theorem protectedDone_preserved {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st st' : EvalState ONH hN)
    (hperm : ∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → st'.emitted y = (d : WithTop ℝ))
    {X : Fin ONH.K} {v : ℝ} {doneRev : List (EvalPiece ONH.K)}
    (hdone : ProtectedDone H ONH st X v doneRev) :
    ProtectedDone H ONH st' X v doneRev := by
  intro q hq
  cases q with
  | reg c => exact protectedBefore_preserved H st st' hperm (hdone (.reg c) hq)
  | unreg lo hi =>
    intro y hy hrun htime
    exact protected_emission_preserved H st st' hperm hy (hdone (.unreg lo hi) hq y hy hrun htime)

/-- Splits and bookkeeping that leave emissions and lifecycle status unchanged
preserve the protected lifecycle invariant exactly. -/
theorem protectedLifecycle_of_same_emitted_status {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st st' : EvalState ONH hN) (hem : st'.emitted = st.emitted) (hs : st'.status = st.status)
    (hlife : ProtectedLifecycle H ONH st) : ProtectedLifecycle H ONH st' := by
  refine ⟨?_, ?_⟩
  · intro y hy hne
    rw [hem] at hne ⊢
    exact hlife.emitted_exact y hy hne
  · intro X hX y hy hanc
    rw [hs] at hX
    rw [hem]
    exact hlife.retired_complete X hX y hy hanc

/-- A live-status write introduces no new retirement obligation. -/
theorem live_protectedLifecycle {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (X : Fin ONH.K) (lo ex : ℝ) (ps : List (EvalPiece ONH.K))
    (hlife : ProtectedLifecycle H ONH st) :
    ProtectedLifecycle H ONH {st with status := Function.update st.status X (.live lo ex ps)} := by
  refine ⟨hlife.emitted_exact, ?_⟩
  intro Y hY y hy hanc
  by_cases hYX : Y = X
  · subst Y; simp only [Function.update_self] at hY; cases hY
  · change Function.update st.status X (.live lo ex ps) Y = .retired at hY
    rw [Function.update_of_ne hYX] at hY
    exact hlife.retired_complete Y hY y hy hanc

/-- An empty valid piece list means all children have retired; the protected
lifecycle invariant therefore makes the entire internal subtree complete. -/
theorem protected_complete_of_empty_pieces {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (X : Fin ONH.K) (hXI : ONH.isInternal X = true)
    (cuts : Finset ℕ) (hpv : PiecesValid ONH X cuts st [])
    (hlife : ProtectedLifecycle H ONH st) :
    ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
      st.emitted y = targetDist phys H.sources (D.proj y) := by
  intro y hy hanc
  obtain ⟨c, hpc, hyc⟩ := child_below_of_internal ONH hXI hanc
  rcases hpv.cover c hpc with hret | hreg | ⟨lo, hi, hmem, _⟩
  · exact hlife.retired_complete c hret y hy hyc
  · cases hreg
  · cases hmem

end SSSP.Evaluation
