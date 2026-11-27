import SSSP.Local.RuntimeMiddleJoinStream

/-! Actual source construction supplies every separate grid required by the
middle scan. This is derived from the constructor's retained cutoff cache. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed}

 def RuntimeMiddleGridPresence (prelude : StoredLocalTypeIData p) : Prop :=
  ∀B,2≤(computed.trees B).block.graph.n →(prelude.cutoffs.2 B).classID=none →
    (prelude.separate B).isSome=true

 theorem buildStoredLocalTypeIData_gridPresence (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    RuntimeMiddleGridPresence (buildStoredLocalTypeIData p hmst hlarge).val := by
  intro B hns hnone
  let cutoffs := (buildStoredLocalCutoffs p hmst hlarge).val
  change ((buildRuntimeSeparateGrids p cutoffs.1 cutoffs.2).val B).isSome=true
  rw [buildRuntimeSeparateGrids,buildDependentTable_val,buildRuntimeSeparateGrid_present]
  have hn : (cutoffs.2 B).classID=none := hnone
  simp only [hns,decide_true,hn,Option.isNone_none,Bool.true_and]

 theorem buildStoredLocalTypeIPrelude_gridPresence (H : PosGraph) (tree : SpanningTree H.toMultigraph)
    (hmst : tree.IsMST) (hlarge : 2*(L H.n)^4<H.n) :
    RuntimeMiddleGridPresence (buildStoredLocalTypeIPrelude H tree hmst hlarge).val.localData := by
  unfold buildStoredLocalTypeIPrelude
  simp only [Comp.bind_val',Comp.pure_val]
  exact buildStoredLocalTypeIData_gridPresence hmst hlarge

 theorem buildRuntimeMiddleBlockEvents_originals
    (prelude : StoredLocalTypeIData p) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) :
    (buildRuntimeMiddleBlockEvents p prelude hlarge B).val.map RuntimeMiddleJoinEvent.original=
      (readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h =>h)).val.map
        (fun source =>(⟨B,source⟩ : (B : Fin computed.prepared.partition.size)×RuntimeMiddleJoinSource p prelude B)) := by
  have h := classifyRuntimeMiddleJoinList_originals p prelude hlarge B unaligned grid hgrid
    (readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h =>h)).val
  unfold buildRuntimeMiddleBlockEvents
  simp only [Comp.emit_val]
  split
  · rename_i i hc
    have hbad := unaligned.symm.trans hc
    cases hbad
  · rename_i hc
    split
    · rename_i hg
      have hbad := hgrid.symm.trans hg
      cases hbad
    · rename_i actual hg
      have he : actual=grid := Option.some.inj (hg.symm.trans hgrid)
      subst actual
      simpa only [buildRuntimeMiddleActiveEvents,Comp.emit_val,Comp.bindWith_val,Comp.bind_val'] using h

end SSSP.Local
