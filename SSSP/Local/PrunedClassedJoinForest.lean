import SSSP.Local.ClassedGriddedJoinForest
import SSSP.Local.FlattenedForestThresholds
import SSSP.Primitives.TerminalPrunedBottleneck
import SSSP.Local.TerminalPrunedHeightOrder

/-! Integer-class reconstruction, direct class-cache construction, equal-class
suppression and terminal pruning form one implemented forest backend. Exact
original event connectivity is preserved at its certified grid boundaries. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def classedForestTerminal {n : ℕ} (source : GriddedJoinForest n) :
    Fin n→Fin (n+(sortLocalJoinRecords source.source.records).val.length) :=
  enumeratedKruskalLeaf (sortLocalJoinRecords source.source.records).val

 theorem ClassedGriddedJoinForest.records_nonnegative {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedGriddedJoinForest events) :
    ∀r∈output.gridded.source.records,0≤r.2.2 :=by
  rw [output.source_eq]
  exact output.source.records_nonnegative

structure PrunedClassedJoinForest {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) where
  source : ClassedGriddedJoinForest events
  nonnegative : ∀u,0≤source.gridded.source.merges.height u
  flattened : ClassFlattenedForest source.gridded.source.forest (classedForestTerminal source.gridded) source.gridded.classes
  height : Fin (n+(sortLocalJoinRecords source.gridded.source.records).val.length)→ℝ
  height_eq : ∀u,height u=roundedForestHeight source.gridded nonnegative u
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest (classedForestTerminal source.gridded) height

noncomputable def buildPrunedClassedJoinForest {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) : Comp (PrunedClassedJoinForest events) :=
  Comp.bind (buildClassedGriddedJoinForest events) fun source =>
    have hn:=source.gridded.source.height_nonnegative source.records_nonnegative
    Comp.bind (flattenForestClasses source.gridded.source.forest (classedForestTerminal source.gridded) source.gridded.classes) fun flat =>
    Comp.bind (buildRoundedForestHeights source.gridded hn) fun height =>
    Comp.bind (TerminalForestPruning.buildTerminalPrunedForest flat.rewired.forest
      (classedForestTerminal source.gridded) height.val) fun pruned =>
      Comp.pure ⟨source,hn,flat,height.val,height.property,pruned⟩

 theorem buildPrunedClassedJoinForest_cost {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) (hn : 1≤n) :
    (buildPrunedClassedJoinForest events).cost≤
      2*grid.len+297*events.length+3*n*ufB1 n+226*n+2 :=by
  let run:=buildClassedGriddedJoinForest events
  let source:=run.val
  have hnonneg:=source.gridded.source.height_nonnegative source.records_nonnegative
  let flat:=flattenForestClasses source.gridded.source.forest (classedForestTerminal source.gridded) source.gridded.classes
  let height:=buildRoundedForestHeights source.gridded hnonneg
  let pruned:=TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest
    (classedForestTerminal source.gridded) height.val.val
  have hs:=buildClassedGriddedJoinForest_cost events hn
  have hf:=flattenForestClasses_cost source.gridded.source.forest (classedForestTerminal source.gridded) source.gridded.classes
  have hh:=buildRoundedForestHeights_cost source.gridded hnonneg
  have hp:=TerminalForestPruning.buildTerminalPrunedForest_cost flat.val.rewired.forest
    (classedForestTerminal source.gridded) height.val.val
  have hlength : source.gridded.source.records.length=events.length :=by
    rw [source.source_eq,source.source.source_records,List.length_map]
    exact source.source.ordered_perm.length_eq
  have hwidth : n+(sortLocalJoinRecords source.gridded.source.records).val.length=n+events.length :=by
    rw [sortLocalJoinRecords_length,hlength]
  have hf' : flat.cost≤55*(n+events.length)+2*n+1 :=hf.trans_eq (by rw [hwidth])
  have hh' : height.cost=5*(n+events.length) :=hh.trans (congrArg (fun k=>5*k) hwidth)
  have hp' : pruned.cost≤110*(n+events.length)+2*n+3 :=hp.trans_eq (by rw [hwidth])
  change run.cost≤_ at hs
  simp only [buildPrunedClassedJoinForest,Comp.bind_cost',Comp.pure_cost]
  change run.cost+(flat.cost+(height.cost+(pruned.cost+0)))≤_
  omega

 theorem PrunedClassedJoinForest.boundary {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : PrunedClassedJoinForest events)
    (i : Fin grid.len) (u v : Fin n) :
    forestBottleneckValue output.result.forest output.result.height output.result.terminalLeaf u v≤(grid.base i : WithTop ℝ) ↔
      Relation.ReflTransGen (fun a b=>
        strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (2*grid.base i) a b ∨
        strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (2*grid.base i) b a) u v :=by
  rw [output.result.bottleneck]
  have hheight : output.height=roundedForestHeight output.source.gridded output.nonnegative :=funext output.height_eq
  rw [hheight,flattenedForestBottleneck_eq]
  have hr : roundedForestHeight output.source.gridded output.nonnegative=
      output.source.gridded.source.merges.height :=funext (output.source.rounded_eq output.nonnegative)
  rw [hr]
  have hb := congrArg (fun r : RecordedJoinForest n =>
    forestBottleneckValue r.forest r.merges.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords r.records).val) u v)
    output.source.source_eq
  change forestBottleneckValue output.source.gridded.source.forest
    output.source.gridded.source.merges.height
    (enumeratedKruskalLeaf (sortLocalJoinRecords output.source.gridded.source.records).val) u v ≤ _ ↔ _
  rw [hb]
  exact output.source.source.boundary i u v

 theorem PrunedClassedJoinForest.size_le {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : PrunedClassedJoinForest events) :
    output.result.size≤2*n :=output.result.size_le

 theorem PrunedClassedJoinForest.terminal_injective {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : PrunedClassedJoinForest events) :
    Function.Injective output.result.terminalLeaf :=
  output.result.terminalLeaf_injective (enumeratedKruskalLeaf_injective _)

end SSSP.Local
