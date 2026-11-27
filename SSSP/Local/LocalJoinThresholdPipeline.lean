import SSSP.Local.ThresholdConstruction
import SSSP.Local.LocalJoinSemantics
import SSSP.Local.LocalJoinKruskal
import SSSP.Local.LocalTreeJoinRecords

/-! Connect the actual returned threshold arrays to event construction. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

/-- Run a supplied concrete threshold computation and feed its returned `th`
array into every state-to-owner join event. All upstream work is retained. -/
noncomputable def buildThresholdJoinRecords {k : ℕ}
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    Comp (List (LocalJoinRecord k)) :=
  Comp.bind thresholds fun tables => buildLocalJoinRecords G T D index tables.th trees states cuts

theorem buildThresholdJoinRecords_cost {k : ℕ}
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    (buildThresholdJoinRecords G T D thresholds index trees states cuts).cost ≤
      thresholds.cost + 5*trees.length + 8*states.length + 8*cuts.length := by
  have h := buildLocalJoinRecords_cost G T D index thresholds.val.th trees states cuts
  simp only [buildThresholdJoinRecords,Comp.bind_cost']
  omega

theorem buildThresholdJoinRecords_exact {k : ℕ}
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (htree : ∀ x y w, IsBlockMSTEdge (localRadialParams G T D) x y w ↔
      (x,y,w) ∈ trees ∨ (y,x,w) ∈ trees)
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀ z, z ∈ states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀ e, e ∈ cuts ↔ e ∈ D.cutEdges)
    (leW : ℝ → Prop) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D index (buildThresholdJoinRecords G T D thresholds index trees states cuts).val leW a b ↔
      JoinEdge G T D leW a b := by
  exact localJoinRecords_exact G T D index thresholds.val.th (congrFun thresholds.val.th_eq)
    trees htree states hs cuts hc leW a b

/-- Retain the actual selected block-tree edge records and consume the returned
threshold table, before emitting the combined join-event array. -/
noncomputable def buildSelectedThresholdJoinRecords {k : ℕ}
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (embed : ∀ B, Fin (blockMultigraph (localRadialParams G T D) B).n →
      StateVertex (localRadialParams G T D))
    (blocks : List (Fin (localRadialParams G T D).numBlocks))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    Comp (List (LocalJoinRecord k)) :=
  Comp.bind (buildAllBlockTreeRecords (localRadialParams G T D) embed blocks) fun trees =>
    buildThresholdJoinRecords G T D thresholds index trees states cuts

theorem buildSelectedThresholdJoinRecords_exact {k : ℕ}
    (thresholds : Comp (ThresholdData G T D)) (index : JoinVertex G T D ≃ Fin k)
    (embed : ∀ B, Fin (blockMultigraph (localRadialParams G T D) B).n →
      StateVertex (localRadialParams G T D))
    (he : ∀ B i, embed B i = (blockStateEquiv (localRadialParams G T D) B i).val)
    (blocks : List (Fin (localRadialParams G T D).numBlocks)) (hb : ∀ B, B ∈ blocks)
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀ z, z ∈ states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀ e, e ∈ cuts ↔ e ∈ D.cutEdges)
    (leW : ℝ → Prop) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D index
      (buildSelectedThresholdJoinRecords G T D thresholds index embed blocks states cuts).val leW a b ↔
      JoinEdge G T D leW a b := by
  exact buildThresholdJoinRecords_exact G T D thresholds index _
    (buildAllBlockTreeRecords_exact (localRadialParams G T D) embed he blocks hb)
    states hs cuts hc leW a b

end SSSP.Local
