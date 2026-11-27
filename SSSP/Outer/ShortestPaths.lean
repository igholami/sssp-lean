import SSSP.Outer.StoredOuterSeeding
import SSSP.Outer.ShortestPathCases
import SSSP.Model.CertifiedComposition
import SSSP.Outer.Algorithm
import SSSP.Local.OwnerConstruction
import SSSP.Evaluation.SlotCost
import SSSP.Evaluation.StoredHierarchyRuntime
import SSSP.Outer.OwnerCoordinateProvider
import SSSP.Primitives.ScaledDistanceRecovery
import SSSP.Auxiliary.ProjectedRouting
import SSSP.Outer.RetainedScaledOwnerCoordinates
import SSSP.Outer.RetainedPositivePrefix
import SSSP.Primitives.RetainedScaledDistanceRecovery

/-!
Algorithm 7 composition and its correctness interfaces.

The composition lemmas expose hierarchy-emission bounds as interfaces. The
public results in `TheoremMain` discharge those interfaces using the evaluator's
feasibility and protected-emission theorems.

The positive branch retains the computed scaled graph, selected MST, owner
arrays and projected routing graph. Outer preprocessing, hierarchy evaluation
and tight-parent distance recovery consume those returned fields and retain
their computation traces.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SSSP.Outer

open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation SSSP.Auxiliary

/-- Evaluate the pruned outer hierarchy with the source's native state as its sole offer. -/
noncomputable def evaluateOuter {G : PosGraph} (s : Fin G.n)
    (R : OuterHierarchyResult G) : Comp (Fin G.n → ℝ) :=
  (buildPrunedOrderedHierarchy R.H_out R.c0_eq R.isAnc_root).bindWith fun hierarchy hHierarchy =>
    have hex : hierarchy.IsExactAnc := hHierarchy.symm ▸
      buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root
    have hc0 : (mkOuterSeededForHierarchy s R hierarchy).c0 = 2 := by
      change hierarchy.c0 = 2
      rw [hHierarchy, buildPrunedOrderedHierarchy_c0]
      exact R.c0_eq
    Comp.bind (evaluateHierarchyStoredRuntime (mkOuterSeededForHierarchy s R hierarchy) hex hc0
      [(R.nativeEntry s, 0)]) fun out =>extractRealDist R.D_out out.emitted

/-- The exact-copy and no-underestimate properties suffice for the final physical minimum. -/
theorem evaluateOuter_exact_of_emission_bounds {G : PosGraph} (s : Fin G.n)
    (R : OuterHierarchyResult G)
    (hfeasible : ∀ x, G.toMultigraph.dist s (R.D_out.proj x) ≤
      (evaluateHierarchy (mkOuterSeededStored s R)
        (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root)
        [(R.nativeEntry s, 0)]).val.emitted x)
    (hprotected : ∀ x, (mkOuterSeededStored s R).Protected x →
      (evaluateHierarchy (mkOuterSeededStored s R)
        (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root)
        [(R.nativeEntry s, 0)]).val.emitted x =
          G.toMultigraph.dist s (R.D_out.proj x)) :
    ∀ v, ((evaluateOuter s R).val v : WithTop ℝ) = G.toMultigraph.dist s v := by
  unfold evaluateOuter
  simp only [Comp.bindWith_val,Comp.bind_val']
  unfold mkOuterSeededStored at *
  rw [(evaluateHierarchyStoredRuntime_refines (mkOuterSeededForHierarchy s R
      (buildPrunedOrderedHierarchy R.H_out R.c0_eq R.isAnc_root).val)
    (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root)
    (mkOuterSeededStored_c0 s R) [(R.nativeEntry s,0)]).val_eq]
  apply extractRealDist_exact_of_bounds s R.D_out _ hfeasible
  intro v
  obtain ⟨y, hy, hp⟩ := mkOuterSeededStored_exists_protected s R v
  exact ⟨y, hy, (hprotected y hp).trans (by rw [hy])⟩

/-- Traced exact fallback: dense Dijkstra followed by a copy of its labels. -/
noncomputable def positiveFallback (G : PosGraph) (s : Fin G.n) : Comp (Fin G.n → ℝ) :=
  Comp.bind (dijkstraDense G.toMultigraph s) fun dres =>
    Comp.emitN .realCopy G.n (fun c => (dres.distOut c).untopD 0)

theorem positiveFallback_correct (G : PosGraph) (s : Fin G.n) :
    ∀ v, ((positiveFallback G s).val v : WithTop ℝ) = G.toMultigraph.dist s v := by
  intro v
  unfold positiveFallback
  simp only [Comp.bind_val', Comp.emitN_val]
  have hd := (dijkstraDense_correct G.toMultigraph s).1 v
  obtain ⟨d, hdeq, _, _, _⟩ := G.toMultigraph.dist_eq_coe_of_reachable (G.connected s v)
  rw [hd, hdeq]; rfl

/-- Guarded proof reference for the routed continuation. The default executes
`positiveRoutedRetained` with an erased certificate from the routing support. -/
noncomputable def positiveRouted (G : PosGraph) (s : Fin G.n)
    {T : SpanningTree (scaledPosGraph G 7).toMultigraph} (hmst : T.IsMST)
    (data : OwnerConstructionData (scaledPosGraph G 7) T ((L (scaledPosGraph G 7).n) ^ 64))
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) : Comp (Fin G.n → ℝ) :=
  if hP : cert.P = (2:ℝ) ^ certPExp (projectedPivotGraph data.decomp) then
    Comp.bind (buildStoredOwnerTreeData data.decomp data.assignment data.owner_eq) fun tree =>
    Comp.bind (buildOuterHierarchyWithOwnerCoordinates data.decomp cert hmst tree
      (ownerCoordinateProviderWithTables G hmst data cert _ hP)) fun R =>
    Comp.bind (evaluateOuter (G := scaledPosGraph G 7) s R) fun labels =>
      recoverScaledDistances G 7 s labels
  else positiveFallback G s

/-- The routed continuation keeps the actual scaled graph in every graph read. -/
noncomputable def positiveRoutedRetained (G : PosGraph) (s : Fin G.n)
    (H : PosGraph) (hH : H=scaledPosGraph G 7)
    {T : SpanningTree H.toMultigraph} (hmst : T.IsMST)
    (data : OwnerConstructionData H T ((L H.n)^64))
    (cert : RouteCertificate (projectedPivotGraph data.decomp))
    (hP : cert.P=(2:ℝ)^certPExp (projectedPivotGraph data.decomp)) : Comp (Fin G.n→ℝ) :=
  Comp.bind (buildStoredOwnerTreeData data.decomp data.assignment data.owner_eq) fun tree =>
  Comp.bind (buildOuterHierarchyWithOwnerCoordinates data.decomp cert hmst tree
    (retainedScaledOwnerCoordinates G H hH hmst data cert _ hP)) fun R =>
  Comp.bind (evaluateOuter (G:=H) (Fin.cast (by rw [hH] : G.n=H.n) s) R) fun labels =>
    recoverRetainedScaledDistances G H hH s labels

 theorem positiveRoutedRetained_reference (G : PosGraph) (s : Fin G.n)
    {T : SpanningTree (scaledPosGraph G 7).toMultigraph} (hmst : T.IsMST)
    (data : OwnerConstructionData (scaledPosGraph G 7) T ((L G.n)^64))
    (cert : RouteCertificate (projectedPivotGraph data.decomp))
    (hP : cert.P=(2:ℝ)^certPExp (projectedPivotGraph data.decomp)) :
    positiveRoutedRetained G s (scaledPosGraph G 7) rfl hmst data cert hP=
      positiveRouted G s hmst data cert := by
  unfold positiveRoutedRetained positiveRouted
  rw [dif_pos hP]
  simp only [retainedScaledOwnerCoordinates_reference,recoverRetainedScaledDistances_reference,
    Fin.cast_refl,Fin.cast_eq_self,id_eq]

/-- Execute the MST and decomposition on the returned scaled weight cache,
then construct and route its retained projected graph. -/
noncomputable def retainedPositiveSuffix (G : PosGraph) (s : Fin G.n)
    (H : PosGraph) (hH : H=scaledPosGraph G 7) : LVComp (Fin G.n→ℝ) :=
  LVComp.seq (LVComp.ofComp (buildRetainedPositivePrefix H)) fun frame =>
    LVComp.seqWith (nameOwnerRoutes frame.data.decomp frame.data.pivotFlags frame.data.pivotFlags_spec)
      fun outcome supported =>
        have stretch : outcome.val.P=(2:ℝ)^certPExp (projectedPivotGraph frame.data.decomp) :=
          (nameOwnerRoutes_spec frame.data.decomp frame.data.pivotFlags frame.data.pivotFlags_spec outcome supported).1
        LVComp.ofComp (positiveRoutedRetained G s H hH frame.isMST frame.data outcome.val stretch)

/-- The erased support certificate removes a real equality/power test while
preserving the complete distribution of values and operation traces. -/
theorem retainedPositiveSuffix_reference (G : PosGraph) (s : Fin G.n) :
    retainedPositiveSuffix G s (scaledPosGraph G 7) rfl=
      LVComp.seq (LVComp.ofComp (buildRetainedPositivePrefix (scaledPosGraph G 7))) fun frame =>
        LVComp.seq (nameOwnerRoutes frame.data.decomp frame.data.pivotFlags frame.data.pivotFlags_spec) fun cert =>
          LVComp.ofComp (positiveRouted G s frame.isMST frame.data cert) := by
  unfold retainedPositiveSuffix
  congr 1
  funext frame
  apply LVComp.seqWith_eq_seq
  intro outcome supported
  have stretch : outcome.val.P=(2:ℝ)^certPExp (projectedPivotGraph frame.data.decomp) :=
    (nameOwnerRoutes_spec frame.data.decomp frame.data.pivotFlags frame.data.pivotFlags_spec outcome supported).1
  exact congrArg LVComp.ofComp (positiveRoutedRetained_reference G s frame.isMST frame.data outcome.val stretch)

/-- The positive branch consumes the actual scaled graph and every retained
MST, owner, routing, outer-hierarchy, evaluation and recovery result. -/
noncomputable def positiveShortestPaths (G : PosGraph) (s : Fin G.n) : LVComp (Fin G.n→ℝ) :=
  LVComp.seq (LVComp.ofComp (buildScaledPosGraph G 7)) fun scaled =>
    retainedPositiveSuffix G s scaled.val scaled.property

/-- Algorithm 7: contract zeros, select a base branch, or run the outer hierarchy pipeline. -/
noncomputable def shortestPaths (G : Multigraph) (s : Fin G.n) :
    LVComp (G.SSSPOutput s) :=
  let z := contractZeroComponents G s
  let zc := z.val
  LVComp.seq (LVComp.ofComp z) fun _ =>
    dispatchStoredShortestPathCases zc.Gc.n
      (fun _ => LVComp.ofComp (singletonBranch G s zc))
      (fun _ => LVComp.ofComp (boundedBranch G s zc))
      (fun _ => LVComp.seq (positiveShortestPaths zc.Gc zc.sc) fun dist =>
        LVComp.ofComp (restoreSSSPOutput G s zc dist))

/-- Equality is used only in this proof; execution keeps the returned graph. -/
theorem retainedPositiveSuffix_correct_of_evaluateOuter (G : PosGraph) (s : Fin G.n)
    (H : PosGraph) (hH : H=scaledPosGraph G 7)
    (heval : ∀R : OuterHierarchyResult (scaledPosGraph G 7),∀v,
      ((evaluateOuter (G:=scaledPosGraph G 7) s R).val v : WithTop ℝ)=
        (scaledPosGraph G 7).toMultigraph.dist s v) :
    LVComp.AlwaysCorrect (retainedPositiveSuffix G s H hH)
      (fun d =>∀v,(d v : WithTop ℝ)=G.toMultigraph.dist s v) := by
  subst H
  rw [retainedPositiveSuffix_reference]
  refine LVComp.seq_alwaysCorrect _ _ (fun _=>True) _ (LVComp.ofComp_alwaysCorrect _ _ trivial) ?_
  intro frame hp
  refine LVComp.seq_alwaysCorrect _ _ (fun _=>True) _ (fun _ _=>trivial) ?_
  intro cert hc
  apply LVComp.ofComp_alwaysCorrect
  unfold positiveRouted
  split_ifs with hP
  · simp only [Comp.bind_val']
    exact recoverScaledDistances_correct G 7 s _ (heval _)
  · exact positiveFallback_correct G s

/-- Correctness of the outer pipeline follows from exact hierarchy evaluations. -/
theorem positiveShortestPaths_correct_of_evaluateOuter (G : PosGraph) (s : Fin G.n)
    (heval : ∀R : OuterHierarchyResult (scaledPosGraph G 7),∀v,
      ((evaluateOuter (G:=scaledPosGraph G 7) s R).val v : WithTop ℝ)=
        (scaledPosGraph G 7).toMultigraph.dist s v) :
    LVComp.AlwaysCorrect (positiveShortestPaths G s)
      (fun d =>∀v,(d v : WithTop ℝ)=G.toMultigraph.dist s v) := by
  unfold positiveShortestPaths
  refine LVComp.seq_alwaysCorrect _ _ (fun _=>True) _ (LVComp.ofComp_alwaysCorrect _ _ trivial) ?_
  intro scaled hs
  exact retainedPositiveSuffix_correct_of_evaluateOuter G s scaled.val scaled.property heval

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
  rw [dispatchStoredShortestPathCases_eq]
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
