import SSSP.Outer.AlgorithmCorrectness
import SSSP.Outer.StoredOuterConstruction

/-! End-to-end composition consuming the stored large-local constructor.
This variant retains the actual traces and proves correctness. Its specialized
paper running-time bound is not asserted; global cluster-family/parent/height assembly remains unfinished. Numeric parts, atom
member/arc/vertex tables and hierarchy rank construction are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation SSSP.Auxiliary

noncomputable def positiveRoutedStoredLocal (G : PosGraph) (s : Fin G.n)
    {T : SpanningTree (scaledPosGraph G 7).toMultigraph} (hmst : T.IsMST)
    (data : OwnerConstructionData (scaledPosGraph G 7) T ((L (scaledPosGraph G 7).n)^64))
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) : Comp (Fin G.n → ℝ) :=
  if hP : cert.P = (2 : ℝ)^certPExp (projectedPivotGraph data.decomp) then
    Comp.bind (buildStoredOwnerTreeData data.decomp data.assignment data.owner_eq) fun tree =>
    Comp.bind (ownerCoordinateProviderWithTables G hmst data cert _ hP) fun coordinates =>
    Comp.bind (buildOuterHierarchyPreparedLocal data.decomp cert hmst coordinates.tables tree
      coordinates.coordinate coordinates.coordinate_eq) fun result =>
    Comp.bind (evaluateOuter (G := scaledPosGraph G 7) s result) fun labels =>
      recoverScaledDistances G 7 s labels
  else positiveFallback G s

theorem positiveRoutedStoredLocal_correct (G : PosGraph) (s : Fin G.n)
    {T : SpanningTree (scaledPosGraph G 7).toMultigraph} (hmst : T.IsMST)
    (data : OwnerConstructionData (scaledPosGraph G 7) T ((L (scaledPosGraph G 7).n)^64))
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) :
    ∀ v, ((positiveRoutedStoredLocal G s hmst data cert).val v : WithTop ℝ) = G.toMultigraph.dist s v := by
  unfold positiveRoutedStoredLocal
  split_ifs
  · simp only [Comp.bind_val']
    exact recoverScaledDistances_correct G 7 s _
      (evaluateOuter_correct (G := scaledPosGraph G 7) s _)
  · exact positiveFallback_correct G s

noncomputable def positiveShortestPathsStoredLocal (G : PosGraph) (s : Fin G.n) :
    LVComp (Fin G.n → ℝ) :=
  let H := scaledPosGraph G 7
  let mst := buildMST H.toMultigraph H.connected H.n_pos
  let decomposition := buildOwnerConstructionData H mst.val ((L H.n)^64) (one_le_pow₀ (L_ge_one H.n))
  LVComp.seq (LVComp.ofComp (buildScaledPosGraph G 7)) fun _ =>
  LVComp.seq (LVComp.ofComp mst) fun _ =>
  LVComp.seq (LVComp.ofComp decomposition) fun _ =>
  LVComp.seq (nameRoutes (projectedPivotGraph decomposition.val.decomp)) fun cert =>
    LVComp.ofComp (positiveRoutedStoredLocal G s
      (buildMST_isMST H.toMultigraph H.connected H.n_pos) decomposition.val cert)

theorem positiveShortestPathsStoredLocal_correct (G : PosGraph) (s : Fin G.n) :
    LVComp.AlwaysCorrect (positiveShortestPathsStoredLocal G s)
      (fun distances => ∀ v, (distances v : WithTop ℝ) = G.toMultigraph.dist s v) := by
  unfold positiveShortestPathsStoredLocal
  dsimp only
  refine LVComp.seq_alwaysCorrect _ _ (fun _ => True) _ ?_ ?_
  · exact LVComp.ofComp_alwaysCorrect _ _ trivial
  intro _ _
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
  exact positiveRoutedStoredLocal_correct G s _ _ cert

noncomputable def shortestPathsStoredLocal (G : Multigraph) (s : Fin G.n) : LVComp (G.SSSPOutput s) :=
  let zero := contractZeroComponents G s
  LVComp.seq (LVComp.ofComp zero) fun _ =>
    if hs : zero.val.Gc.n = 1 then LVComp.ofComp (singletonBranch G s zero.val)
    else if zero.val.Gc.n ≤ (L zero.val.Gc.n)^64 then LVComp.ofComp (boundedBranch G s zero.val)
    else LVComp.seq (positiveShortestPathsStoredLocal zero.val.Gc zero.val.sc) fun distances =>
      LVComp.ofComp (restoreSSSPOutput G s zero.val distances)

theorem shortestPathsStoredLocal_correct (G : Multigraph) (s : Fin G.n) :
    LVComp.AlwaysCorrect (shortestPathsStoredLocal G s) (fun output => output.IsCorrect) := by
  unfold shortestPathsStoredLocal
  dsimp only
  refine LVComp.seq_alwaysCorrect _ _ (fun _ => True) _ ?_ ?_
  · exact LVComp.ofComp_alwaysCorrect _ _ trivial
  intro _ _
  split_ifs with hsingle hbounded
  · exact LVComp.ofComp_alwaysCorrect _ _ (singletonBranch_correct _ _ _ hsingle)
  · exact LVComp.ofComp_alwaysCorrect _ _ (boundedBranch_correct _ _ _)
  · refine LVComp.seq_alwaysCorrect _ _
      (fun distances => ∀ v, (distances v : WithTop ℝ) =
        (contractZeroComponents G s).val.Gc.toMultigraph.dist
          (contractZeroComponents G s).val.sc v) _ ?_ ?_
    · exact positiveShortestPathsStoredLocal_correct _ _
    intro distances hd
    exact LVComp.ofComp_alwaysCorrect _ _ (restoreSSSPOutput_correct _ _ _ distances hd)

end SSSP.Outer
