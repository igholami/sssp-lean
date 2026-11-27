import SSSP.Local.RuntimeLocalForestPipeline

/-! Local forest construction consuming an actual supplied owner result.
Only erased ownership/pivot/cut invariants are supplied beside those arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalRadialCacheFromOwners"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalNamedSupportsFromOwners"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalTypeIPreludeFromOwners"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalTypeIPreludeFromOwners_gridPresence"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalTypeIPreludeFromOwners_lowerBound"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalInnerPipelineFromOwners"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalForestPipelineFromOwners"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] buildOwnerStoredRadialCache computePreparedRuntimeThresholds
  buildRuntimeNamedSupportPrelude buildStoredLocalTypeIData buildRuntimeLocalInnerData
  buildRuntimeJoinPivots buildRuntimeGlobalJoinForest buildRuntimeLocalGlobalExpansion
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
  (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

noncomputable def buildStoredLocalRadialCacheFromOwners : Comp (StoredLocalRadialCacheResult G T) :=
  Comp.map (fun cache =>⟨owners,cache⟩) (buildOwnerStoredRadialCache owners howner hpivots)

noncomputable def buildStoredLocalNamedSupportsFromOwners : Comp (StoredLocalNamedSupportResult G T) :=by
  let radial :=buildStoredLocalRadialCacheFromOwners owners howner hpivots
  let computed :=computePreparedRuntimeThresholds (localRadialParams G T owners.decomp) radial.val.cache.tables
  let supportData :=buildRuntimeNamedSupportPrelude owners howner hpivots radial.val.cache computed.val
  exact ⟨⟨radial.val,computed.val,supportData.val⟩,radial.trace++computed.trace++supportData.trace⟩

noncomputable def buildStoredLocalTypeIPreludeFromOwners (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    Comp (StoredLocalTypeIPrelude G T) :=
  Comp.bind (buildStoredLocalNamedSupportsFromOwners owners howner hpivots) fun source =>
  Comp.bind (buildStoredLocalTypeIData source.supportData hmst hlarge) fun localData =>
    Comp.pure ⟨source,localData⟩

theorem buildStoredLocalTypeIPreludeFromOwners_gridPresence (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    RuntimeMiddleGridPresence (buildStoredLocalTypeIPreludeFromOwners owners howner hpivots hmst hlarge).val.localData :=by
  unfold buildStoredLocalTypeIPreludeFromOwners
  simp only [Comp.bind_val',Comp.pure_val]
  exact buildStoredLocalTypeIData_gridPresence hmst hlarge

theorem buildStoredLocalTypeIPreludeFromOwners_lowerBound (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    RuntimeSeparateLowerBound (buildStoredLocalTypeIPreludeFromOwners owners howner hpivots hmst hlarge).val.localData :=by
  unfold buildStoredLocalTypeIPreludeFromOwners
  simp only [Comp.bind_val',Comp.pure_val]
  exact buildStoredLocalTypeIData_lowerBound hmst hlarge

noncomputable def buildRuntimeLocalInnerPipelineFromOwners (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    Comp (RuntimeLocalInnerPipeline G T hlarge) :=by
  let source :=buildStoredLocalTypeIPreludeFromOwners owners howner hpivots hmst hlarge
  let inner :=buildRuntimeLocalInnerData source.val.source.supportData source.val.localData hlarge
    (buildStoredLocalTypeIPreludeFromOwners_gridPresence owners howner hpivots hmst hlarge)
  exact ⟨⟨source.val,inner.val⟩,source.trace++inner.trace⟩

noncomputable def buildRuntimeLocalForestPipelineFromOwners (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (hcutsComplete : ∀e,e∈owners.assignment.cutList ↔e∈owners.decomp.cutEdges) :
    Comp (RuntimeLocalForestPipeline G T hlarge) :=by
  let source :=buildRuntimeLocalInnerPipelineFromOwners owners howner hpivots hmst hlarge
  let pivots :=buildRuntimeJoinPivots owners
  have hcuts : ∀e∈owners.assignment.cutList,e∈owners.decomp.cutEdges :=fun e he =>(hcutsComplete e).mp he
  let global :=buildRuntimeGlobalJoinForest source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  let joined :=buildRuntimeLocalGlobalExpansion source.val.inner pivots.val global.val
  have hlower : RuntimeSeparateLowerBound source.val.source.localData :=
    buildStoredLocalTypeIPreludeFromOwners_lowerBound owners howner hpivots hmst hlarge
  have hterminal : source.val.inner.global.val=
      runtimeGlobalTerminalSpec source.val.source.source.supportData source.val.source.localData
        source.val.inner.representative :=funext source.val.inner.global.property
  have horiginals : global.val.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals source.val.source.source.supportData source.val.source.localData pivots.val
        owners.assignment.cutList (runtimeGlobalTerminalSpec source.val.source.source.supportData
          source.val.source.localData source.val.inner.representative) :=by
    rw [show global.val.events.map ClassifiedJoinRecord.original=_ from buildRuntimeGlobalJoinForest_originals
      source.val.source.source.supportData source.val.source.localData pivots.val hmst hlarge
        owners.assignment.cutList hcuts source.val.inner.global.val,hterminal]
  exact ⟨⟨source.val,pivots.val,global.val,joined.val,hlower,hcutsComplete,horiginals⟩,
    source.trace++pivots.trace++global.trace++joined.trace⟩

end SSSP.Local
