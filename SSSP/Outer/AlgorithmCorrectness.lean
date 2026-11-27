import SSSP.Evaluation.RootProtected
import SSSP.Outer.SeedInitialization

/-! Unconditional correctness of the assembled shortest-path algorithm. -/
set_option autoImplicit false

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation

/-- The actual outer evaluation returns the physical distance at every vertex. -/
theorem evaluateOuter_correct {G : PosGraph} (s : Fin G.n)
    (R : OuterHierarchyResult G) :
    ∀ v, ((evaluateOuter s R).val v : WithTop ℝ) = G.toMultigraph.dist s v := by
  have heval := evalHierarchy_correct (mkOuterSeededStored s R)
    (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root)
    [(R.nativeEntry s, 0)] (outer_reducedInitStored_eq s R)
  apply evaluateOuter_exact_of_emission_bounds s R
  · intro x
    simpa only [mkOuterSeededStored,mkOuterSeededForHierarchy, targetDist_single] using heval.1 x
  · intro x hx
    simpa only [mkOuterSeededStored,mkOuterSeededForHierarchy, targetDist_single] using heval.2 x hx

/-- Every terminating positive-graph outcome contains exact physical distances. -/
theorem positiveShortestPaths_correct (G : PosGraph) (s : Fin G.n) :
    LVComp.AlwaysCorrect (positiveShortestPaths G s)
      (fun d => ∀ v, (d v : WithTop ℝ) = G.toMultigraph.dist s v) :=
  positiveShortestPaths_correct_of_evaluateOuter G s
    (fun R => evaluateOuter_correct (G := scaledPosGraph G 7) s R)

/-- Algorithm 7 returns exact original distances and a shortest-path tree on
all terminating runs, including disconnected graphs and zero-length edges. -/
theorem shortestPaths_correct (G : Multigraph) (s : Fin G.n) :
    LVComp.AlwaysCorrect (shortestPaths G s) (fun out => out.IsCorrect) :=
  shortestPaths_correct_of_positiveShortestPaths G s positiveShortestPaths_correct

/-- The Las Vegas computation assigns total probability one to finite terminating
operation traces, including all retried routing trials. -/
theorem shortestPaths_terminating_mass (G : Multigraph) (s : Fin G.n) :
    (∑' run : Comp (G.SSSPOutput s), shortestPaths G s run) = 1 :=
  PMF.tsum_coe (shortestPaths G s)

end SSSP.Outer

