import SSSP.Local.RuntimeThresholdClusterClosure
import SSSP.Local.FlattenedChildThresholds
import SSSP.Primitives.TerminalForestPruningWitnesses

/-! Height and size certificates for the actual densely pruned local forest. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
namespace RuntimePrunedLocalForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimePrunedLocalForest G T D pivots hn hp)

 theorem records_positive : ∀r∈output.source.source.source.gridded.source.records,0<r.2.2 := by
  rw [output.source.source.source.source_eq]
  exact output.source.source.source.source.records_positive

 theorem records_nonnegative : ∀r∈output.source.source.source.gridded.source.records,0≤r.2.2 :=
  fun r hr=>le_of_lt (output.records_positive r hr)

 theorem input_height_parent (u p : Fin ((output.source.source.source.source.computed.prepared.packing.arrays.inverse.size+
      output.source.source.source.source.joinPacking.pivotArrays.inverse.size)+
        (sortLocalJoinRecords output.source.source.source.gridded.source.records).val.length))
    (hp : output.source.source.flattened.rewired.forest.parent u=some p) :
    output.source.height u≤output.source.height p := by
  rw [output.source.height_eq,output.source.height_eq]
  exact flattenedForestHeight_parent _ output.records_nonnegative _ output.source.source.flattened u p hp

 theorem input_parent_positive (u p : Fin ((output.source.source.source.source.computed.prepared.packing.arrays.inverse.size+
      output.source.source.source.source.joinPacking.pivotArrays.inverse.size)+
        (sortLocalJoinRecords output.source.source.source.gridded.source.records).val.length))
    (hp : output.source.source.flattened.rewired.forest.parent u=some p) :
    0<output.source.height p := by
  rw [output.source.height_eq]
  exact flattenedForestHeight_parent_positive _ output.records_positive _ output.source.source.flattened u p hp

 theorem input_height_gap (u p : Fin ((output.source.source.source.source.computed.prepared.packing.arrays.inverse.size+
      output.source.source.source.source.joinPacking.pivotArrays.inverse.size)+
        (sortLocalJoinRecords output.source.source.source.gridded.source.records).val.length))
    (hp : output.source.source.flattened.rewired.forest.parent u=some p) :
    2*output.source.height u≤output.source.height p := by
  have hpositive := output.input_parent_positive u p hp
  rw [output.source.height_eq] at hpositive
  rw [output.source.height_eq,output.source.height_eq]
  exact flattened_child_height_gap _ output.records_nonnegative _
    (fun s=>output.source.source.source.gridded.source.leaf_height_zero output.records_nonnegative _)
    output.source.source.flattened u p hp hpositive

 theorem height_parent (u p : Fin output.result.size) (hp : output.result.forest.parent u=some p) :
    output.result.height u≤output.result.height p :=
  output.result.height_parent output.input_height_parent u p hp

 theorem height_parent_gap (u p : Fin output.result.size) (hp : output.result.forest.parent u=some p) :
    2*output.result.height u≤output.result.height p :=
  output.result.height_parent_gap output.input_height_parent output.input_height_gap u p hp

 theorem parent_positive (u p : Fin output.result.size) (hp : output.result.forest.parent u=some p) :
    0<output.result.height p :=
  output.result.parent_height_positive output.input_parent_positive u p hp

 theorem nonterminal_positive (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C) :
    0<output.result.height C := by
  obtain ⟨s,hs⟩ := output.result.terminal_descendant C
  obtain ⟨child,hchild,_⟩ := TerminalForestPruning.descendant_child output.result.forest C _ hs (hnative s)
  exact output.parent_positive child C hchild

 theorem terminal_height_zero (s : Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size) :
    output.result.height (output.result.terminalLeaf s)=0 := by
  rw [output.result.height_eq]
  change output.source.height (output.result.embed (output.result.terminalLeaf s))=0
  rw [output.result.embed_terminalLeaf,output.source.height_eq]
  exact roundedForestHeight_zero _ _ _
    (output.source.source.source.gridded.source.leaf_height_zero output.records_nonnegative _)
end RuntimePrunedLocalForest
end SSSP.Local
