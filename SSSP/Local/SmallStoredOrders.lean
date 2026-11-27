import SSSP.Local.SmallStoredHeights
import SSSP.Local.HierarchyRankCompleteness

/-! Symmetry makes every light interchild arc impossible in the bounded
single-copy graph. All terminals belong to one component, so zero ranks suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace SSSP.Local.SmallStoredForest
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} (output : SmallStoredForest G)

 theorem terminal_sameComponent (x y : Fin G.n) :
    output.result.forest.sameComponent (output.result.terminalLeaf x) (output.result.terminalLeaf y) := by
  have hraw : forestBottleneckValue output.gridded.source.forest output.gridded.source.merges.height
      (smallForestTerminal output.gridded) x y≤(b_T output.mst.selection.tree x y:WithTop ℝ) :=
    (output.raw_value x y).le
  have hflat := flattenedForestThreshold_forward _ output.nonnegative _ output.flattened x y _ hraw
  have he : output.height=roundedForestHeight output.gridded output.nonnegative := funext output.height_eq
  rw [←he] at hflat
  have hfinal : forestBottleneckValue output.result.forest output.result.height output.result.terminalLeaf x y≤
      (b_T output.mst.selection.tree x y:WithTop ℝ) := by rw [output.result.bottleneck];exact hflat
  by_contra hnot
  have hlca := (output.result.forest.lca_eq_none_iff _ _).mpr hnot
  have htop : (⊤:WithTop ℝ)≤(b_T output.mst.selection.tree x y:WithTop ℝ) := by
    simpa only [forestBottleneckValue,hlca] using hfinal
  simp at htop

 theorem lca_lower (x y : Fin G.n) (C : Fin output.result.size)
    (hC : output.result.forest.lca (output.result.terminalLeaf x) (output.result.terminalLeaf y)=some C) :
    output.result.height C≤b_T output.mst.selection.tree x y := by
  have hflat : output.flattened.rewired.forest.lca (smallForestTerminal output.gridded x) (smallForestTerminal output.gridded y)=
      some (output.result.embed C) := by simpa only [hC,Option.map_some] using (output.result.lca_raw x y).symm
  have hlo := flattened_lca_raw_lower _ output.nonnegative _ output.flattened x y _ hflat
  have hround : output.result.height C=roundedForestHeight output.gridded output.nonnegative (output.result.embed C) :=
    (output.result.height_eq C).trans (output.height_eq _)
  rw [←hround,output.raw_value] at hlo
  exact WithTop.coe_le_coe.mp hlo

 theorem arc_bottleneck (e : Fin (2*G.m)) :
    b_T output.mst.selection.tree ((singleCopyStateGraph G).src e) ((singleCopyStateGraph G).dst e)≤
      (singleCopyStateGraph G).len e := by
  by_cases h : e.val<G.m
  · simp only [singleCopyStateGraph,h,ite_true]
    exact mst_bottleneck_le_edge output.mst.isMST (Or.inl ⟨rfl,rfl⟩)
  · simp only [singleCopyStateGraph,h,ite_false]
    exact mst_bottleneck_le_edge output.mst.isMST (Or.inr ⟨rfl,rfl⟩)

 theorem no_light_interchild (C c1 c2 : Fin output.result.size) (e : Fin (2*G.m))
    (hp1 : output.result.forest.parent c1=some C) (hp2 : output.result.forest.parent c2=some C) (hne : c1≠c2)
    (hs : output.result.forest.IsAncestor c1 (output.result.terminalLeaf ((singleCopyStateGraph G).src e)))
    (ht : output.result.forest.IsAncestor c2 (output.result.terminalLeaf ((singleCopyStateGraph G).dst e)))
    (hlight : (singleCopyStateGraph G).len e<output.result.height C) : False := by
  have hlca := lca_of_distinct_children output.result.forest C c1 c2 _ _ hp1 hp2 hne hs ht
  have hlo := output.lca_lower _ _ C hlca
  exact not_lt_of_ge (hlo.trans (output.arc_bottleneck e)) hlight
end SSSP.Local.SmallStoredForest
