import SSSP.Outer.AlgorithmCorrectness
import SSSP.Outer.TheoremMain

set_option autoImplicit false

namespace SSSP
open SSSP.Model

/-- The assembled computation has correct outputs and a finite expected
recorded-operation bound in the `Comp` and `LVComp` trace semantics. -/
theorem theorem_main (G : Multigraph) (s : Fin G.n) :
    LVComp.AlwaysCorrect (Outer.shortestPaths G s) (fun out => out.IsCorrect) ∧
    LVComp.expectedCost (Outer.shortestPaths G s) ≤
      Outer.shortestPathsWorkConstant * Outer.ssspWork G ∧
    LVComp.expectedCost (Outer.shortestPaths G s) ≠ ⊤ :=
  ⟨Outer.shortestPaths_correct G s, Outer.shortestPaths_expectedCost_le G s,
    Outer.shortestPaths_expectedCost_ne_top G s⟩

/-- A single finite absolute coefficient bounds the expected recorded work of
the trace computation on every input; every supported terminating outcome is
correct. -/
theorem paper_main :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (G : Multigraph) (s : Fin G.n),
      LVComp.AlwaysCorrect (Outer.shortestPaths G s) (fun out => out.IsCorrect) ∧
      LVComp.expectedCost (Outer.shortestPaths G s) ≤
        C * ((G.m : ENNReal) + (G.n : ENNReal) * ENNReal.ofReal (tau G.n)) := by
  refine ⟨Outer.shortestPathsWorkConstant, Outer.shortestPathsWorkConstant_ne_top, ?_⟩
  intro G s
  exact ⟨Outer.shortestPaths_correct G s, Outer.shortestPaths_expectedCost_le G s⟩

end SSSP
