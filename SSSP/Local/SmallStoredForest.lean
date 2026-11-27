import SSSP.Local.SmallMSTThresholds
import SSSP.Local.FlattenedChildThresholds
import SSSP.Local.FlattenedRawParentGap
import SSSP.Local.TerminalPrunedHeightOrder
import SSSP.Primitives.TerminalPrunedBottleneck
import SSSP.Primitives.TerminalForestPruningWitnesses

/-! Actual bounded-branch forest construction from at most n-1 selected edge
records, through reconstruction, grids, class suppression and dense pruning. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def smallForestTerminal {n : ℕ} (grid : GriddedJoinForest n) :
    Fin n→Fin (n+(sortLocalJoinRecords grid.source.records).val.length) :=
  enumeratedKruskalLeaf (sortLocalJoinRecords grid.source.records).val

structure SmallStoredForest (G : PosGraph) where
  mst : SmallMSTRecords G
  gridded : GriddedJoinForest G.n
  records_eq : gridded.source.records=mst.records
  nonnegative : ∀u,0≤gridded.source.merges.height u
  flattened : ClassFlattenedForest gridded.source.forest (smallForestTerminal gridded) gridded.classes
  height : Fin (G.n+(sortLocalJoinRecords gridded.source.records).val.length)→ℝ
  height_eq : ∀u,height u=roundedForestHeight gridded nonnegative u
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest (smallForestTerminal gridded) height

noncomputable def buildSmallStoredForestFromMST (G : PosGraph) (mst : SmallMSTRecords G) : Comp (SmallStoredForest G) :=
    let grid:=gridRecordedJoinForest (buildRecordedJoinForest (Comp.pure mst.records))
    let input : Comp {g : GriddedJoinForest G.n //g.source.records=mst.records}:=⟨⟨grid.val,rfl⟩,grid.trace⟩
    Comp.bind input fun gridded=>
      have hn : ∀r∈gridded.val.source.records,0≤r.2.2 := by
        rw [gridded.property]
        exact fun r hr=>le_of_lt (mst.positive r hr)
      have nonnegative := gridded.val.source.height_nonnegative hn
      Comp.bind (flattenForestClasses gridded.val.source.forest (smallForestTerminal gridded.val) gridded.val.classes) fun flat=>
      Comp.bind (buildRoundedForestHeights gridded.val nonnegative) fun height=>
      Comp.bind (TerminalForestPruning.buildTerminalPrunedForest flat.rewired.forest (smallForestTerminal gridded.val) height.val) fun pruned=>
        Comp.pure ⟨mst,gridded.val,gridded.property,nonnegative,flat,height.val,height.property,pruned⟩

noncomputable def buildSmallStoredForest (G : PosGraph) : Comp (SmallStoredForest G) :=
  Comp.bind (buildSmallMSTRecords G) (buildSmallStoredForestFromMST G)

namespace SmallStoredForest
variable {G : PosGraph} (output : SmallStoredForest G)

 theorem records_positive : ∀r∈output.gridded.source.records,0<r.2.2 := by
  rw [output.records_eq]
  exact output.mst.positive

 theorem records_nonnegative : ∀r∈output.gridded.source.records,0≤r.2.2 :=
  fun r hr=>le_of_lt (output.records_positive r hr)

 theorem records_length : output.gridded.source.records.length+1=G.n := by
  rw [output.records_eq]
  exact output.mst.records_length

 theorem raw_threshold (W : ℝ) (hW : 0≤W) (x y : Fin G.n) :
    forestBottleneckValue output.gridded.source.forest output.gridded.source.merges.height
      (smallForestTerminal output.gridded) x y≤(W:WithTop ℝ) ↔
      StateDirSCC (singleCopyStateGraph G) (fun e=>(singleCopyStateGraph G).len e≤W) x y :=
  output.mst.raw_threshold output.gridded.source output.records_eq W hW x y
end SmallStoredForest
end SSSP.Local
