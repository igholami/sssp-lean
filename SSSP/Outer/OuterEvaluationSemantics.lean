import SSSP.Evaluation.RootSemantics
import SSSP.Outer.SeedInitialization

namespace SSSP.Outer
open SSSP.Model SSSP.Local SSSP.Evaluation

/-- The implemented outer hierarchy evaluation never emits a distance underestimate. -/
theorem outer_emitted_feasible {G : PosGraph} (s : Fin G.n)
    (R : OuterHierarchyResult G) (x : Fin R.D_out.N) :
    G.toMultigraph.dist s (R.D_out.proj x) ≤
      (evaluateHierarchy (mkOuterSeededStored s R)
        (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root)
        [(R.nativeEntry s, 0)]).val.emitted x := by
  have hf := evalHierarchy_feasible (mkOuterSeededStored s R)
    (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root)
    [(R.nativeEntry s, 0)] (fun y v hv => by
      have hpair := List.mem_singleton.mp hv
      cases hpair
      simp only [mkOuterSeededStored,mkOuterSeededForHierarchy, targetDist_single, R.nativeEntry_proj,
        G.toMultigraph.dist_self]
      exact le_refl _) x
  simpa only [mkOuterSeededStored,mkOuterSeededForHierarchy, targetDist_single] using hf

end SSSP.Outer
