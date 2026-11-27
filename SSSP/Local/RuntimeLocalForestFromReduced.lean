import SSSP.Local.RuntimeLocalForestPipeline

/-! Thread the materialized reduced graph through the owner construction.
All later source and forest stages consume these retained owners and arrays.
The equality theorem is a proof transport for existing correctness and cost
lemmas; the executed prefix reads the supplied graph. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalRadialCacheFromReduced"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalRadialCacheFromReduced_eq"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalNamedSupportsFromReduced"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalNamedSupportsFromReduced_eq"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalTypeIPreludeFromReduced"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalTypeIPreludeFromReduced_eq"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalInnerPipelineFromReduced"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalInnerPipelineFromReduced_eq"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalForestPipelineFromReduced"
run_cmd Lean.modifyEnv fun env =>
 Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalForestPipelineFromReduced_eq"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

noncomputable def buildStoredLocalRadialCacheFromReduced (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) : Comp (StoredLocalRadialCacheResult G T) := by
 have hb : 1≤localB G.n := one_le_pow₀ (L_ge_one G.n)
 let reducedTree : SpanningTree reduced.toMultigraph := hreduced.symm ▸ reducedSpanningTree G T
 let actualOwners := buildOwnerConstructionData reduced reducedTree (localB G.n) hb
 let owners : Comp (OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) := by
   subst reduced
   exact actualOwners
 have ho : ∀v,owners.val.assignment.owner v=owners.val.decomp.owner v := by
   subst reduced
   exact constructedOwner_owner_eq _ _ _ hb
 have hp : ∀v,v∈owners.val.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) := by
   subst reduced
   exact constructedOwner_pivots _ _ _ hb
 let cache := buildOwnerStoredRadialCache owners.val ho hp
 exact {val:=⟨owners.val,cache.val⟩,trace:=owners.trace++cache.trace}

theorem buildStoredLocalRadialCacheFromReduced_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) :
 buildStoredLocalRadialCacheFromReduced G T reduced hreduced=buildStoredLocalRadialCache G T := by
 subst reduced
 rfl

noncomputable def buildStoredLocalNamedSupportsFromReduced (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) : Comp (StoredLocalNamedSupportResult G T) := by
 have hb : 1≤localB G.n :=one_le_pow₀ (L_ge_one G.n)
 let radial:=buildStoredLocalRadialCacheFromReduced G T reduced hreduced
 let computed:=computePreparedRuntimeThresholds (localRadialParams G T radial.val.owners.decomp) radial.val.cache.tables
 have ho : ∀v,radial.val.owners.assignment.owner v=radial.val.owners.decomp.owner v := by
   subst reduced
   exact constructedOwner_owner_eq _ _ _ hb
 have hp : ∀v,v∈radial.val.owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) := by
   subst reduced
   exact constructedOwner_pivots _ _ _ hb
 let supportData:=buildRuntimeNamedSupportPrelude radial.val.owners ho hp radial.val.cache computed.val
 exact {val:=⟨radial.val,computed.val,supportData.val⟩,trace:=radial.trace++computed.trace++supportData.trace}

theorem buildStoredLocalNamedSupportsFromReduced_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) :
 buildStoredLocalNamedSupportsFromReduced G T reduced hreduced=buildStoredLocalNamedSupports G T := by
 subst reduced
 rfl

noncomputable def buildStoredLocalTypeIPreludeFromReduced (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) : Comp (StoredLocalTypeIPrelude G T) :=
 Comp.bind (buildStoredLocalNamedSupportsFromReduced G T reduced hreduced) fun source =>
 Comp.bind (buildStoredLocalTypeIData source.supportData hmst hlarge) fun localData =>
 Comp.pure ⟨source,localData⟩

theorem buildStoredLocalTypeIPreludeFromReduced_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) :
 buildStoredLocalTypeIPreludeFromReduced G T hmst hlarge reduced hreduced=buildStoredLocalTypeIPrelude G T hmst hlarge := by
 subst reduced
 rfl

noncomputable def buildRuntimeLocalInnerPipelineFromReduced (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) : Comp (RuntimeLocalInnerPipeline G T hlarge) := by
 let source := buildStoredLocalTypeIPreludeFromReduced G T hmst hlarge reduced hreduced
 have presence : RuntimeMiddleGridPresence source.val.localData := by
   subst reduced
   exact buildStoredLocalTypeIPrelude_gridPresence G T hmst hlarge
 let inner := buildRuntimeLocalInnerData source.val.source.supportData source.val.localData hlarge presence
 exact {val:=⟨source.val,inner.val⟩,trace:=source.trace++inner.trace}

theorem buildRuntimeLocalInnerPipelineFromReduced_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) :
 buildRuntimeLocalInnerPipelineFromReduced G T hmst hlarge reduced hreduced=buildRuntimeLocalInnerPipeline G T hmst hlarge := by
 subst reduced
 rfl

noncomputable def buildRuntimeLocalForestPipelineFromReduced (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) : Comp (RuntimeLocalForestPipeline G T hlarge) := by
  let source := buildRuntimeLocalInnerPipelineFromReduced G T hmst hlarge reduced hreduced
  let owners := source.val.source.source.radial.owners
  let pivots := buildRuntimeJoinPivots owners
  have hcuts : ∀e∈owners.assignment.cutList,e∈owners.decomp.cutEdges := by
    subst reduced
    intro e he
    exact (buildRuntimeLocalInnerPipeline_cutList G T hmst hlarge e).mp he
  let global := buildRuntimeGlobalJoinForest source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  let joined := buildRuntimeLocalGlobalExpansion source.val.inner pivots.val global.val
  have hlower : RuntimeSeparateLowerBound source.val.source.localData := by
    subst reduced
    exact buildStoredLocalTypeIPrelude_lowerBound G T hmst hlarge
  have hterminal : source.val.inner.global.val=
      runtimeGlobalTerminalSpec source.val.source.source.supportData source.val.source.localData
        source.val.inner.representative := funext source.val.inner.global.property
  have horiginals : global.val.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals source.val.source.source.supportData source.val.source.localData pivots.val
        owners.assignment.cutList (runtimeGlobalTerminalSpec source.val.source.source.supportData
          source.val.source.localData source.val.inner.representative) := by
    rw [show global.val.events.map ClassifiedJoinRecord.original=_ from buildRuntimeGlobalJoinForest_originals
      source.val.source.source.supportData source.val.source.localData pivots.val hmst hlarge
        owners.assignment.cutList hcuts source.val.inner.global.val,hterminal]
  exact ⟨⟨source.val,pivots.val,global.val,joined.val,hlower,
      (by subst reduced;exact fun e =>buildRuntimeLocalInnerPipeline_cutList G T hmst hlarge e),horiginals⟩,
    source.trace++pivots.trace++global.trace++joined.trace⟩


theorem buildRuntimeLocalForestPipelineFromReduced_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
 (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) :
 buildRuntimeLocalForestPipelineFromReduced G T hmst hlarge reduced hreduced=buildRuntimeLocalForestPipeline G T hmst hlarge := by
 subst reduced
 rfl

end SSSP.Local
