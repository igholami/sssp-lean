import SSSP.Outer.Algorithm
import SSSP.Local.OwnerConstruction
import SSSP.Evaluation.SlotCost

/-!
Algorithm 7 composition and its correctness interfaces.

The correctness results in this module deliberately state the remaining semantic
assumption: exactness of hierarchy evaluation. The recursive evaluator currently
has structural and operation-count specifications, but no end-to-end protected
emission theorem. Consequently these composition lemmas do not prove Theorem 1.

The underlying outer-state builder also records operation budgets around semantic
constructions, including block MSTs, rather than returning the values of the
corresponding traced primitive algorithms. A faithful algorithmic cost proof must
connect those constructions to their traced implementations; composition alone
does not establish that connection.
-/

set_option autoImplicit false

namespace SSSP.Outer

open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation SSSP.Auxiliary

/-- Evaluate the pruned outer hierarchy with the source's native state as its sole offer. -/
noncomputable def evaluateOuter {G : PosGraph} (s : Fin G.n)
    (R : OuterHierarchyResult G) : Comp (Fin G.n → ℝ) :=
  Comp.bind (evaluateHierarchy (mkOuterSeeded s R)
    (pruneHierarchyLinks_isExactAnc R.H_out R.isAnc_root)
    [(R.nativeEntry s, 0)]) fun out =>
      extractRealDist R.D_out out.emitted

/-- The exact-copy and no-underestimate properties suffice for the final physical minimum. -/
theorem evaluateOuter_exact_of_emission_bounds {G : PosGraph} (s : Fin G.n)
    (R : OuterHierarchyResult G)
    (hfeasible : ∀ x, G.toMultigraph.dist s (R.D_out.proj x) ≤
      (evaluateHierarchy (mkOuterSeeded s R)
        (pruneHierarchyLinks_isExactAnc R.H_out R.isAnc_root)
        [(R.nativeEntry s, 0)]).val.emitted x)
    (hprotected : ∀ x, (mkOuterSeeded s R).Protected x →
      (evaluateHierarchy (mkOuterSeeded s R)
        (pruneHierarchyLinks_isExactAnc R.H_out R.isAnc_root)
        [(R.nativeEntry s, 0)]).val.emitted x =
          G.toMultigraph.dist s (R.D_out.proj x)) :
    ∀ v, ((evaluateOuter s R).val v : WithTop ℝ) = G.toMultigraph.dist s v := by
  unfold evaluateOuter
  simp only [Comp.bind_val']
  apply extractRealDist_exact_of_bounds s R.D_out _ hfeasible
  intro v
  obtain ⟨y, hy, hp⟩ := mkOuterSeeded_exists_protected s R v
  exact ⟨y, hy, (hprotected y hp).trans (by rw [hy])⟩

/-- The positive-graph hierarchy pipeline, retaining the MST certificate for its actual output. -/
noncomputable def positiveShortestPaths (G : PosGraph) (s : Fin G.n) :
    LVComp (Fin G.n → ℝ) :=
  let mst := buildMST G.toMultigraph G.connected G.n_pos
  let T := mst.val
  let dec := buildOwnerDecomp G T ((L G.n) ^ 64)
    (one_le_pow₀ (L_ge_one G.n))
  let D := dec.val
  LVComp.seq (LVComp.ofComp mst) fun _ =>
    LVComp.seq (LVComp.ofComp dec) fun _ =>
      LVComp.seq (nameRoutes (projectedPivotGraph D)) fun cert =>
        LVComp.ofComp (Comp.bind
          (buildOuterHierarchy D cert (buildMST_isMST G.toMultigraph G.connected G.n_pos))
          (evaluateOuter s))

/-- Algorithm 7: contract zeros, select a base branch, or run the outer hierarchy pipeline. -/
noncomputable def shortestPaths (G : Multigraph) (s : Fin G.n) :
    LVComp (G.SSSPOutput s) :=
  let z := contractZeroComponents G s
  let zc := z.val
  LVComp.seq (LVComp.ofComp z) fun _ =>
    if zc.Gc.n = 1 then LVComp.ofComp (singletonBranch G s zc)
    else if zc.Gc.n ≤ (L zc.Gc.n) ^ 64 then LVComp.ofComp (boundedBranch G s zc)
    else LVComp.seq (positiveShortestPaths zc.Gc zc.sc) fun dist =>
      LVComp.ofComp (restoreSSSPOutput G s zc dist)

/-- Correctness of the outer pipeline follows from exactness of its hierarchy evaluations. -/
theorem positiveShortestPaths_correct_of_evaluateOuter
    (G : PosGraph) (s : Fin G.n)
    (heval : ∀ R : OuterHierarchyResult G, ∀ v,
      ((evaluateOuter s R).val v : WithTop ℝ) = G.toMultigraph.dist s v) :
    LVComp.AlwaysCorrect (positiveShortestPaths G s)
      (fun d => ∀ v, (d v : WithTop ℝ) = G.toMultigraph.dist s v) := by
  unfold positiveShortestPaths
  dsimp only
  refine LVComp.seq_alwaysCorrect _ _ (fun _ => True) _ ?_ ?_
  · exact LVComp.ofComp_alwaysCorrect _ _ trivial
  intro _ _
  refine LVComp.seq_alwaysCorrect _ _ (fun _ => True) _ ?_ ?_
  · exact LVComp.ofComp_alwaysCorrect _ _ trivial
  intro _ _
  refine LVComp.seq_alwaysCorrect _ _ (fun _ => True) _ ?_ ?_
  · exact fun _ _ => trivial
  intro cert _
  apply LVComp.ofComp_alwaysCorrect
  simpa only [Comp.bind_val'] using heval _

/-- Algorithm composition preserves exactness once the positive hierarchy branch is exact. -/
theorem shortestPaths_correct_of_positiveShortestPaths
    (G : Multigraph) (s : Fin G.n)
    (hpos : ∀ (P : PosGraph) (t : Fin P.n),
      LVComp.AlwaysCorrect (positiveShortestPaths P t)
        (fun d => ∀ v, (d v : WithTop ℝ) = P.toMultigraph.dist t v)) :
    LVComp.AlwaysCorrect (shortestPaths G s) (fun out => out.IsCorrect) := by
  unfold shortestPaths
  dsimp only
  refine LVComp.seq_alwaysCorrect _ _ (fun _ => True) _ ?_ ?_
  · exact LVComp.ofComp_alwaysCorrect _ _ trivial
  intro _ _
  split_ifs with hsingle hbounded
  · exact LVComp.ofComp_alwaysCorrect _ _ (singletonBranch_correct _ _ _ hsingle)
  · exact LVComp.ofComp_alwaysCorrect _ _ (boundedBranch_correct _ _ _)
  · refine LVComp.seq_alwaysCorrect _ _
      (fun d => ∀ v, (d v : WithTop ℝ) =
        (contractZeroComponents G s).val.Gc.toMultigraph.dist
          (contractZeroComponents G s).val.sc v) _ ?_ ?_
    · exact hpos _ _
    intro d hd
    exact LVComp.ofComp_alwaysCorrect _ _ (restoreSSSPOutput_correct _ _ _ d hd)

end SSSP.Outer
