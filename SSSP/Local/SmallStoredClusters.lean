import SSSP.Local.SmallStoredHeights
import SSSP.Local.ForestThresholdClosure

/-! Exact raw-threshold components of returned small-branch internal nodes. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace SSSP.Local.SmallStoredForest
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} (output : SmallStoredForest G)

noncomputable abbrev rawLevel (C : Fin output.result.size) : ℝ := output.gridded.source.merges.height (output.result.embed C)

 theorem rawLevel_nonnegative (C : Fin output.result.size) : 0≤output.rawLevel C := output.nonnegative _

 theorem rawLevel_le_height (C : Fin output.result.size) : output.rawLevel C≤2*output.result.height C := by
  rw [output.result.height_eq,output.height_eq]
  exact (roundedForestHeight_approx output.gridded output.nonnegative (output.result.embed C)).2

 theorem embed_class_kept (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C) :
    output.flattened.keep (output.result.embed C)=true := by
  obtain ⟨s,t,hlca⟩ := output.result.packing.nonterminal_witness C hnative
  have ha := (output.flattened.rewired.forest.lca_is_common_ancestor hlca).1
  exact ((output.flattened.rewired.ancestor _ _ (output.flattened.terminal_kept s)).mp ha).2

 theorem embed_not_terminal (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C) :
    output.flattened.terminalFlags (output.result.embed C)=false := by
  apply Bool.eq_false_iff.mpr
  intro hflag
  obtain ⟨s,hs⟩ := (output.flattened.terminalFlags_eq _).mp hflag
  exact hnative s (output.result.embed_injective ((output.result.embed_terminalLeaf s).trans hs))

 theorem threshold_cluster_closed (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C)
    (x y : Fin G.n) (hx : output.result.forest.IsAncestor C (output.result.terminalLeaf x))
    (hSCC : StateDirSCC (singleCopyStateGraph G) (fun e=>(singleCopyStateGraph G).len e≤output.rawLevel C) x y) :
    output.result.forest.IsAncestor C (output.result.terminalLeaf y) := by
  have hkeep := output.embed_class_kept C hnative
  have hterminal := output.embed_not_terminal C hnative
  have hrawx := ((output.flattened.rewired.ancestor _ _ (output.flattened.terminal_kept x)).mp
    ((output.result.terminal_ancestor_raw_iff C x).mp hx)).1
  have hbound := (output.raw_threshold _ (output.rawLevel_nonnegative C) x y).mpr hSCC
  have hyraw : output.gridded.source.forest.IsAncestor (output.result.embed C) (smallForestTerminal output.gridded y) := by
    cases hlca : output.gridded.source.forest.lca (smallForestTerminal output.gridded x) (smallForestTerminal output.gridded y) with
    | none=>
      have htop : (⊤:WithTop ℝ)≤(output.rawLevel C:WithTop ℝ) := by simpa only [forestBottleneckValue,hlca] using hbound
      simp at htop
    | some R=>
      have hR : output.gridded.source.merges.height R≤output.rawLevel C := by
        simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using hbound
      exact forest_threshold_subtree_closed _ _ (output.gridded.source.height_parent output.records_nonnegative)
        (output.result.embed C) _ _ R
        (fun p hp=>flattened_raw_parent_gap _ output.records_nonnegative _ output.flattened _ p hkeep hterminal hp) hrawx hlca hR
  apply (output.result.terminal_ancestor_raw_iff C y).mpr
  exact (output.flattened.rewired.ancestor _ _ (output.flattened.terminal_kept y)).mpr ⟨hyraw,hkeep⟩

 theorem threshold_cluster_scc (C : Fin output.result.size) (x y : Fin G.n)
    (hx : output.result.forest.IsAncestor C (output.result.terminalLeaf x))
    (hy : output.result.forest.IsAncestor C (output.result.terminalLeaf y)) :
    StateDirSCC (singleCopyStateGraph G) (fun e=>(singleCopyStateGraph G).len e≤output.rawLevel C) x y := by
  have hrawx := ((output.flattened.rewired.ancestor _ _ (output.flattened.terminal_kept x)).mp
    ((output.result.terminal_ancestor_raw_iff C x).mp hx)).1
  have hrawy := ((output.flattened.rewired.ancestor _ _ (output.flattened.terminal_kept y)).mp
    ((output.result.terminal_ancestor_raw_iff C y).mp hy)).1
  apply (output.raw_threshold _ (output.rawLevel_nonnegative C) x y).mp
  cases hlca : output.gridded.source.forest.lca (smallForestTerminal output.gridded x) (smallForestTerminal output.gridded y) with
  | none=>
    exact False.elim ((output.gridded.source.forest.lca_eq_none_iff _ _).mp hlca
      ((output.gridded.source.forest.sameComponent_iff_exists_common _ _).mpr ⟨output.result.embed C,hrawx,hrawy⟩))
  | some R=>
    have ha := output.gridded.source.forest.lca_isAncestor_of_common hlca hrawx hrawy
    have hheight := output.gridded.source.height_ancestor output.records_nonnegative (output.result.embed C) R ha
    simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using hheight
end SSSP.Local.SmallStoredForest
