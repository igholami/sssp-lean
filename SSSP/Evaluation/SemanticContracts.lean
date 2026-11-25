import SSSP.Evaluation.SlotCorrectness
import SSSP.Evaluation.SlotPotential

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

def VisitChildFeasSpec {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (sources : List (Fin phys.n × ℝ)) (env : ClipEnv ONH) (X : Fin ONH.K)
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
    FeasInv ONH sources st →
    FeasInv ONH sources (visitChild c u v cap (some bX) st).val

end SSSP.Evaluation
