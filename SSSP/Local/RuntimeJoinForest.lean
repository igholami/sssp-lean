import SSSP.Local.RuntimeJoinRecordConstruction
import SSSP.Local.RecordedJoinForest
import SSSP.Local.LocalJoinWeights

/-! Actual returned reconstruction forest has precisely the local directed
threshold SCCs, including arbitrary runtime MST choices. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

 theorem runtimeSelectedTreeRecords_nonnegative {G : PosGraph} (P : RadialParams G) {n : ℕ}
    (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
    (arcs : List (RadialArcRecord P)) (table : ∀B,RuntimeSelectedTreeBlock P index partition arcs B)
    (blocks : List (Fin partition.size)) :
    ∀r∈(buildRuntimeSelectedTreeRecords P index partition arcs table blocks).val,0≤r.2.2 := by
  intro r hr
  rw [buildRuntimeSelectedTreeRecords_val] at hr
  simp only [List.mem_flatMap,List.mem_map] at hr
  obtain ⟨B,_,e,_,he⟩ := hr
  have hw : (table B).block.graph.w e=r.2.2 := congrArg (fun r : StateTreeRecord P=>r.2.2) he
  exact hw ▸ (table B).block.graph.w_nonneg e

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  {n : ℕ} (index : StateVertex (localRadialParams G T D) ≃ Fin n)
  (partition : RuntimeBlockPartition (localRadialParams G T D) index)
  (arcs : List (RadialArcRecord (localRadialParams G T D)))
  (ha : ∀x y kind,(x,y,kind)∈arcs ↔ (localRadialParams G T D).HasArc x y kind)

 theorem runtimeJoinRecords_nonnegative {k : ℕ} (joinIndex : JoinVertex G T D ≃ Fin k)
    (bundle : Comp ((∀B,RuntimeSelectedTreeBlock (localRadialParams G T D) index partition arcs B) ×
      LocalPropagationTables (localRadialParams G T D)))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    ∀r∈(buildRuntimeJoinRecords G T D index partition arcs joinIndex bundle states cuts).val,0≤r.2.2 :=
  localJoinRecords_nonnegative G T D joinIndex bundle.val.2.threshold (congrFun bundle.val.2.threshold_eq) _
    (runtimeSelectedTreeRecords_nonnegative (localRadialParams G T D) index partition arcs bundle.val.1
      (List.finRange partition.size)) states cuts

include ha in
 theorem runtimeRecordedJoinForest_scc (hmst : T.IsMST) {k : ℕ} (joinIndex : JoinVertex G T D ≃ Fin k)
    (bundle : Comp ((∀B,RuntimeSelectedTreeBlock (localRadialParams G T D) index partition arcs B) ×
      LocalPropagationTables (localRadialParams G T D)))
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀z,z∈states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    let output := (buildRecordedJoinForest (buildRuntimeJoinRecords G T D index partition arcs joinIndex bundle states cuts)).val
    ∀(W : ℝ),0≤W → ∀x y,
      forestBottleneckValue output.forest output.merges.height
        (enumeratedKruskalLeaf (sortLocalJoinRecords output.records).val)
        (joinIndex (.inl x)) (joinIndex (.inl y))≤(W:WithTop ℝ) ↔
        DirThresholdSCC G T D (fun w=>w≤W) x y := by
  dsimp only
  intro W hW x y
  let records := buildRuntimeJoinRecords G T D index partition arcs joinIndex bundle states cuts
  let output := (buildRecordedJoinForest records).val
  have hn : ∀r∈output.records,0≤r.2.2 := runtimeJoinRecords_nonnegative G T D index partition arcs joinIndex bundle states cuts
  rw [output.threshold hn _ _ W hW,localRecordConnectivity_index G T D joinIndex output.records W (.inl x) (.inl y)]
  have hr : StoredJoinEdge G T D joinIndex output.records (fun w=>w≤W)=
      RuntimeJoinEdge G T D index partition arcs (fun B=>(bundle.val.1 B).block) W := by
    funext a b
    exact propext (buildRuntimeJoinRecords_exact G T D index partition arcs joinIndex bundle states hs cuts hc W a b)
  rw [hr]
  exact runtimeJoin_scc G T D index partition arcs ha (fun B=>(bundle.val.1 B).block) hmst W hW x y

end SSSP.Local
