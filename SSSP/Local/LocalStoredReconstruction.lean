import SSSP.Local.LocalJoinThresholdPipeline
import SSSP.Local.LocalJoinReconstruction
import SSSP.Local.LocalJoinWeights

/-! Local event reconstruction from retained threshold and block-MST outputs. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

noncomputable def buildStoredLocalReconstruction {k : ℕ}
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (embed : ∀ B, Fin (blockMultigraph (localRadialParams G T D) B).n → StateVertex (localRadialParams G T D))
    (blocks : List (Fin (localRadialParams G T D).numBlocks))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    Comp (Σ records : List (LocalJoinRecord k),
      KruskalMergeState k (k+(sortLocalJoinRecords records).val.length)) :=
  let events := buildSelectedThresholdJoinRecords G T D thresholds index embed blocks states cuts
  let reconstruction := buildLocalJoinKruskal events.val
  ⟨⟨events.val,reconstruction.val⟩,events.trace ++ reconstruction.trace⟩

 theorem selectedLocalReconstruction_scc {k : ℕ} (hmst : T.IsMST)
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (embed : ∀ B, Fin (blockMultigraph (localRadialParams G T D) B).n → StateVertex (localRadialParams G T D))
    (he : ∀ B i, embed B i = (blockStateEquiv (localRadialParams G T D) B i).val)
    (blocks : List (Fin (localRadialParams G T D).numBlocks)) (hb : ∀ B, B ∈ blocks)
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀ z, z ∈ states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀ e, e ∈ cuts ↔ e ∈ D.cutEdges) :
    let output := (buildStoredLocalReconstruction G T D thresholds index embed blocks states cuts).val
    ∀ (F : RootedForest (k+(sortLocalJoinRecords output.1).val.length)), F.parent = output.2.parent →
    ∀ (W : ℝ), 0 ≤ W → ∀ (x y : StateVertex (localRadialParams G T D)),
      forestBottleneckValue F output.2.height (enumeratedKruskalLeaf (sortLocalJoinRecords output.1).val)
        (index (.inl x)) (index (.inl y)) ≤ (W : WithTop ℝ) ↔
        DirThresholdSCC G T D (fun w => w ≤ W) x y := by
  dsimp only
  intro F hF W hW x y
  let records := (buildSelectedThresholdJoinRecords G T D thresholds index embed blocks states cuts).val
  have hn : ∀ e ∈ records, 0 ≤ e.2.2 := by
    exact localJoinRecords_nonnegative G T D index thresholds.val.th (congrFun thresholds.val.th_eq)
      _ (blockTreeRecords_nonnegative (localRadialParams G T D) embed blocks) states cuts
  exact buildLocalJoinKruskal_scc G T D hmst index records hn F hF W hW
    (buildSelectedThresholdJoinRecords_exact G T D thresholds index embed he blocks hb states hs cuts hc
      (fun w => w ≤ W)) x y

/-- Materialize a rooted forest from the strictly increasing returned parent
identifiers; the acyclicity proof is derived from the actual merge execution. -/
noncomputable def buildStoredLocalForest {k : ℕ}
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (embed : ∀ B, Fin (blockMultigraph (localRadialParams G T D) B).n → StateVertex (localRadialParams G T D))
    (blocks : List (Fin (localRadialParams G T D).numBlocks))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    Comp (Σ records : List (LocalJoinRecord k),
      Σ state : KruskalMergeState k (k+(sortLocalJoinRecords records).val.length),
        {F : RootedForest (k+(sortLocalJoinRecords records).val.length) // F.parent=state.parent}) := by
  let upstream := buildStoredLocalReconstruction G T D thresholds index embed blocks states cuts
  let records := upstream.val.1
  let merges := upstream.val.2
  let size := k+(sortLocalJoinRecords records).val.length
  let rank : Fin size → ℕ := fun v => size-v.val
  have hp : MergeParentsIncreasing merges := buildLocalJoinKruskal_parents records
  have hr : ∀ v p, merges.parent v=some p → rank p<rank v := by
    intro v p h
    have hh := hp v p h
    have hv : v.val < size := v.isLt
    have hq : p.val < size := p.isLt
    dsimp only [rank]
    omega
  let forest := buildRankedForest merges.parent rank hr
  exact ⟨⟨records,merges,forest.val,rfl⟩,upstream.trace++forest.trace⟩

theorem storedLocalForest_scc {k : ℕ} (hmst : T.IsMST)
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (embed : ∀ B, Fin (blockMultigraph (localRadialParams G T D) B).n → StateVertex (localRadialParams G T D))
    (he : ∀ B i, embed B i = (blockStateEquiv (localRadialParams G T D) B i).val)
    (blocks : List (Fin (localRadialParams G T D).numBlocks)) (hb : ∀ B, B ∈ blocks)
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀ z, z ∈ states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀ e, e ∈ cuts ↔ e ∈ D.cutEdges) :
    let output := (buildStoredLocalForest G T D thresholds index embed blocks states cuts).val
    ∀ (W : ℝ), 0 ≤ W → ∀ (x y : StateVertex (localRadialParams G T D)),
      forestBottleneckValue output.2.2.val output.2.1.height
        (enumeratedKruskalLeaf (sortLocalJoinRecords output.1).val)
        (index (.inl x)) (index (.inl y)) ≤ (W : WithTop ℝ) ↔
        DirThresholdSCC G T D (fun w => w ≤ W) x y := by
  dsimp only
  intro W hW x y
  exact selectedLocalReconstruction_scc G T D hmst thresholds index embed he blocks hb states hs cuts hc
    _ (buildStoredLocalForest G T D thresholds index embed blocks states cuts).val.2.2.property W hW x y

end SSSP.Local
