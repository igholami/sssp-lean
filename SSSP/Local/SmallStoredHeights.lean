import SSSP.Local.SmallStoredForest
import SSSP.Local.RuntimeLocalTerminals
import SSSP.Local.FlattenedPositiveParents

/-! Leaf, height, size and exact raw bottleneck certificates for the bounded
branch's returned selected-edge reconstruction and dense forest. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Local.SmallStoredForest
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} (output : SmallStoredForest G)

 theorem terminal_injective : Function.Injective (smallForestTerminal output.gridded) :=
  enumeratedKruskalLeaf_injective _

 theorem terminal_is_leaf (s : Fin G.n) : ∀u,output.gridded.source.forest.parent u≠some (smallForestTerminal output.gridded s) :=
  output.gridded.source.leaf_noIncoming s

 theorem input_height_parent (u p : Fin (G.n+(sortLocalJoinRecords output.gridded.source.records).val.length))
    (hp : output.flattened.rewired.forest.parent u=some p) : output.height u≤output.height p := by
  rw [output.height_eq,output.height_eq]
  exact flattenedForestHeight_parent _ output.records_nonnegative _ output.flattened u p hp

 theorem input_parent_positive (u p : Fin (G.n+(sortLocalJoinRecords output.gridded.source.records).val.length))
    (hp : output.flattened.rewired.forest.parent u=some p) : 0<output.height p := by
  rw [output.height_eq]
  exact flattenedForestHeight_parent_positive _ output.records_positive _ output.flattened u p hp

 theorem input_height_gap (u p : Fin (G.n+(sortLocalJoinRecords output.gridded.source.records).val.length))
    (hp : output.flattened.rewired.forest.parent u=some p) : 2*output.height u≤output.height p := by
  have hpos:=output.input_parent_positive u p hp
  rw [output.height_eq] at hpos
  rw [output.height_eq,output.height_eq]
  exact flattened_child_height_gap _ output.records_nonnegative _
    (fun s=>output.gridded.source.leaf_height_zero output.records_nonnegative _)
    output.flattened u p hp hpos

 theorem height_parent (u p : Fin output.result.size) (hp : output.result.forest.parent u=some p) :
    output.result.height u≤output.result.height p :=
  output.result.height_parent output.input_height_parent u p hp

 theorem height_parent_gap (u p : Fin output.result.size) (hp : output.result.forest.parent u=some p) :
    2*output.result.height u≤output.result.height p :=
  output.result.height_parent_gap output.input_height_parent output.input_height_gap u p hp

 theorem parent_positive (u p : Fin output.result.size) (hp : output.result.forest.parent u=some p) :
    0<output.result.height p := output.result.parent_height_positive output.input_parent_positive u p hp

 theorem nonterminal_positive (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C) :
    0<output.result.height C := by
  obtain ⟨s,hs⟩ := output.result.terminal_descendant C
  obtain ⟨child,hchild,_⟩ := TerminalForestPruning.descendant_child output.result.forest C _ hs (hnative s)
  exact output.parent_positive child C hchild

 theorem terminal_height_zero (s : Fin G.n) : output.result.height (output.result.terminalLeaf s)=0 := by
  rw [output.result.height_eq]
  change output.height (output.result.embed (output.result.terminalLeaf s))=0
  rw [output.result.embed_terminalLeaf,output.height_eq]
  exact roundedForestHeight_zero _ _ _ (output.gridded.source.leaf_height_zero output.records_nonnegative _)

 theorem raw_value (x y : Fin G.n) :
    forestBottleneckValue output.gridded.source.forest output.gridded.source.merges.height
      (smallForestTerminal output.gridded) x y=(b_T output.mst.selection.tree x y:WithTop ℝ) := by
  let bound:=b_T output.mst.selection.tree x y
  have hb : 0≤bound := b_T_nonneg _ _ _
  have hSCC : StateDirSCC (singleCopyStateGraph G) (fun e=>(singleCopyStateGraph G).len e≤bound) x y :=
    (singleCopy_scc_iff_b_T G output.mst.selection.tree output.mst.isMST hb (fun h h'=>h.trans h') x y).mpr (le_refl _)
  have hbound := (output.raw_threshold bound hb x y).mpr hSCC
  cases hlca : output.gridded.source.forest.lca (smallForestTerminal output.gridded x) (smallForestTerminal output.gridded y) with
  | none=>
    have htop : (⊤:WithTop ℝ)≤(bound:WithTop ℝ) := by simpa only [forestBottleneckValue,hlca] using hbound
    simp at htop
  | some C=>
    have hC := output.nonnegative C
    have hself : forestBottleneckValue output.gridded.source.forest output.gridded.source.merges.height
        (smallForestTerminal output.gridded) x y≤(output.gridded.source.merges.height C:WithTop ℝ) := by
      simp only [forestBottleneckValue,hlca,le_refl]
    have hSCC' := (output.raw_threshold _ hC x y).mp hself
    have hlo := (singleCopy_scc_iff_b_T G output.mst.selection.tree output.mst.isMST hC (fun h h'=>h.trans h') x y).mp hSCC'
    have hhi : output.gridded.source.merges.height C≤bound := by simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using hbound
    have he : output.gridded.source.merges.height C=bound := le_antisymm hhi hlo
    simp only [forestBottleneckValue,hlca,he]
    rfl
end SSSP.Local.SmallStoredForest
