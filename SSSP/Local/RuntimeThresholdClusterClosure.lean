import SSSP.Local.RuntimePrunedLocalForest
import SSSP.Local.TerminalPrunedHeightOrder
import SSSP.Local.FlattenedRawParentGap
import SSSP.Local.ForestThresholdClosure

/-! A returned dense internal node is an exact non-strict SCC at its retained
raw merge height. In particular its threshold SCC paths stay in its subtree. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
namespace RuntimePrunedLocalForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimePrunedLocalForest G T D pivots hn hp)

noncomputable abbrev rawLevel (C : Fin output.result.size) : ℝ :=
  output.source.source.source.gridded.source.merges.height (output.result.embed C)

 theorem rawLevel_nonnegative (C : Fin output.result.size) : 0≤output.rawLevel C :=
  output.source.source.source.heights_nonnegative _

 theorem rawLevel_le_height (C : Fin output.result.size) : output.rawLevel C≤2*output.result.height C := by
  rw [output.result.height_eq,output.source.height_eq]
  exact (roundedForestHeight_approx output.source.source.source.gridded
    output.source.source.source.heights_nonnegative (output.result.embed C)).2

 theorem embed_class_kept (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C) :
    output.source.source.flattened.keep (output.result.embed C)=true := by
  obtain ⟨s,t,hlca⟩ := output.result.packing.nonterminal_witness C hnative
  have ha := (output.source.source.flattened.rewired.forest.lca_is_common_ancestor hlca).1
  exact ((output.source.source.flattened.rewired.ancestor _ _
    (output.source.source.flattened.terminal_kept s)).mp ha).2

 theorem embed_not_terminal (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C) :
    output.source.source.flattened.terminalFlags (output.result.embed C)=false := by
  apply Bool.eq_false_iff.mpr
  intro hflag
  obtain ⟨s,hs⟩ := (output.source.source.flattened.terminalFlags_eq _).mp hflag
  have he : output.result.embed (output.result.terminalLeaf s)=output.result.embed C :=
    (output.result.embed_terminalLeaf s).trans hs
  exact hnative s (output.result.embed_injective he)

 theorem threshold_cluster_closed (C : Fin output.result.size)
    (hnative : ∀s,output.result.terminalLeaf s≠C)
    (x y : Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (hx : output.result.forest.IsAncestor C (output.result.terminalLeaf x))
    (hSCC : DirThresholdSCC G T D (fun w=>w≤output.rawLevel C)
      (output.source.source.source.source.computed.prepared.packing.index.symm x)
      (output.source.source.source.source.computed.prepared.packing.index.symm y)) :
    output.result.forest.IsAncestor C (output.result.terminalLeaf y) := by
  let grid := output.source.source.source.gridded
  let flat := output.source.source.flattened
  have hr : ∀r∈grid.source.records,0≤r.2.2 := by
    rw [output.source.source.source.source_eq]
    exact fun r h=>le_of_lt (output.source.source.source.source.records_positive r h)
  have hkeep := output.embed_class_kept C hnative
  have hterminal := output.embed_not_terminal C hnative
  have hinputx := (output.result.terminal_ancestor_raw_iff C x).mp hx
  have hrawx := ((flat.rewired.ancestor _ _ (flat.terminal_kept x)).mp hinputx).1
  have hW := grid.source.height_nonnegative hr (output.result.embed C)
  have hbound := (output.source.source.source.terminal_scc _ hW x y).mpr hSCC
  have hyraw : grid.source.forest.IsAncestor (output.result.embed C) (output.source.source.source.terminal y) := by
    cases hlca : grid.source.forest.lca (output.source.source.source.terminal x) (output.source.source.source.terminal y) with
    | none=>
      dsimp only [grid] at hlca
      have htop : (⊤:WithTop ℝ)≤(output.rawLevel C:WithTop ℝ) := by
        simpa only [forestBottleneckValue,hlca] using hbound
      simp at htop
    | some R=>
      dsimp only [grid] at hlca
      have hR : grid.source.merges.height R≤output.rawLevel C := by
        simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using hbound
      exact forest_threshold_subtree_closed grid.source.forest grid.source.merges.height
        (grid.source.height_parent hr) (output.result.embed C) _ _ R
        (fun p hp=>flattened_raw_parent_gap grid hr _ flat _ p hkeep hterminal hp) hrawx hlca hR
  apply (output.result.terminal_ancestor_raw_iff C y).mpr
  exact (flat.rewired.ancestor _ _ (flat.terminal_kept y)).mpr ⟨hyraw,hkeep⟩

 theorem threshold_cluster_scc (C : Fin output.result.size)
    (x y : Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (hx : output.result.forest.IsAncestor C (output.result.terminalLeaf x))
    (hy : output.result.forest.IsAncestor C (output.result.terminalLeaf y)) :
    DirThresholdSCC G T D (fun w=>w≤output.rawLevel C)
      (output.source.source.source.source.computed.prepared.packing.index.symm x)
      (output.source.source.source.source.computed.prepared.packing.index.symm y) := by
  let grid := output.source.source.source.gridded
  let flat := output.source.source.flattened
  have hr : ∀r∈grid.source.records,0≤r.2.2 := by
    rw [output.source.source.source.source_eq]
    exact fun r h=>le_of_lt (output.source.source.source.source.records_positive r h)
  have hrawx := ((flat.rewired.ancestor _ _ (flat.terminal_kept x)).mp
    ((output.result.terminal_ancestor_raw_iff C x).mp hx)).1
  have hrawy := ((flat.rewired.ancestor _ _ (flat.terminal_kept y)).mp
    ((output.result.terminal_ancestor_raw_iff C y).mp hy)).1
  have hW := grid.source.height_nonnegative hr (output.result.embed C)
  apply (output.source.source.source.terminal_scc _ hW x y).mp
  cases hlca : grid.source.forest.lca (output.source.source.source.terminal x) (output.source.source.source.terminal y) with
  | none=>
    dsimp only [grid] at hlca
    exact False.elim ((grid.source.forest.lca_eq_none_iff _ _).mp hlca
      ((grid.source.forest.sameComponent_iff_exists_common _ _).mpr ⟨output.result.embed C,hrawx,hrawy⟩))
  | some R=>
    dsimp only [grid] at hlca
    have ha := grid.source.forest.lca_isAncestor_of_common hlca hrawx hrawy
    have hheight := grid.source.height_ancestor hr (output.result.embed C) R ha
    simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using hheight
end RuntimePrunedLocalForest
end SSSP.Local
