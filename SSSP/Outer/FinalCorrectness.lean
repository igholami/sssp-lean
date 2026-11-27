import SSSP.Model.ExpectedOperationCounts
import SSSP.Outer.AlgorithmCorrectness
import SSSP.Outer.TheoremMain

/-!
Public correctness and operation-count conclusions for the assembled algorithm.
The MST backend uses the attributed indexed Fibonacci-heap and initializable-array
interfaces in `SSSP.External`; their exact normalized cost contracts are listed
in `scripts/external_axioms.json`. No operation-count premise is supplied by the
caller of these theorems. Counts refer to the audited `Comp`/`LVComp` traces.
-/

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

/-- Expected additions and comparisons of the actual terminating implementation
traces obey the same absolute work bound. -/
theorem theorem_main_operations (G : Multigraph) (s : Fin G.n) :
    LVComp.AlwaysCorrect (Outer.shortestPaths G s) (fun out => out.IsCorrect) ∧
    LVComp.expectedAdditionCount (Outer.shortestPaths G s)+
      LVComp.expectedComparisonCount (Outer.shortestPaths G s)≤
        Outer.shortestPathsWorkConstant*Outer.ssspWork G :=
  ⟨Outer.shortestPaths_correct G s,
    (LVComp.expectedAdditionCount_add_expectedComparisonCount_le_cost _).trans
      (Outer.shortestPaths_expectedCost_le G s)⟩

/-- The paper's comparison-addition conclusion for the recorded implementation. -/
theorem paper_main_operations :
    ∃C : ENNReal,C≠⊤ ∧∀(G : Multigraph)(s : Fin G.n),
      LVComp.AlwaysCorrect (Outer.shortestPaths G s) (fun out => out.IsCorrect) ∧
      LVComp.expectedAdditionCount (Outer.shortestPaths G s)+
        LVComp.expectedComparisonCount (Outer.shortestPaths G s)≤
          C*((G.m : ENNReal)+(G.n : ENNReal)*ENNReal.ofReal (tau G.n)) := by
  refine ⟨Outer.shortestPathsWorkConstant,Outer.shortestPathsWorkConstant_ne_top,?_⟩
  intro G s
  exact theorem_main_operations G s

end SSSP
