import SSSP.Local.RuntimeLocalForestFromOwners
import SSSP.Local.RuntimeLocalForestCost

/-! Cost of the same implemented forest stages for arbitrary retained owner
arrays satisfying their ownership, pivot and cut invariants. Edge-list order
may differ from the canonical separator traversal; no Comp equality or
operation-count premise is required. Owner construction is charged by callers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalRadialCacheFromOwners_cost"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalNamedSupportsFromOwners_cost"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalNamedSupportsFromOwners_sizes"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildStoredLocalTypeIPreludeFromOwners_cost"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalInnerPipelineFromOwners_cost_le"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalForestPipelineFromOwners_cost"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalForestPipelineFromOwners_linear_cost"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalForestPipelineFromOwners_cost_sharp"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildRuntimeLocalForestPipelineFromOwners_cost_le"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] runtimeSeparateSteps buildOwnerStoredRadialCache buildRuntimeLocalForestPipelineFromOwners
 buildStoredLocalTypeIData buildRuntimeLocalInnerData buildRuntimeGlobalJoinForest
 buildRuntimeLocalGlobalExpansion buildRuntimeJoinPivots buildRuntimeNamedSupportPrelude
 computePreparedRuntimeThresholds

theorem buildStoredLocalRadialCacheFromOwners_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hlarge : 2*(L G.n)^4<G.n) :
    ((buildStoredLocalRadialCacheFromOwners owners howner hpivots).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+101000)*(G.n : ℝ)+
      (20*(treeQueryOverhead : ℝ)+217)*((reducedGraph G T).m : ℝ)+120*(G.n : ℝ)*tau G.n+10 := by
  have hc := buildOwnerStoredRadialTables_cost owners howner hpivots hlarge
  rw [←buildOwnerStoredRadialCache_cost_eq] at hc
  change ((buildOwnerStoredRadialCache owners howner hpivots).cost : ℝ)≤_
  generalize he : (buildOwnerStoredRadialCache owners howner hpivots).cost=cost at hc ⊢
  nlinarith only [hc,(Nat.cast_nonneg G.n : (0 : ℝ)≤_)]

theorem buildStoredLocalNamedSupportsFromOwners_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hlarge : 2*(L G.n)^4< G.n) :
    ((buildStoredLocalNamedSupportsFromOwners owners howner hpivots).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+302000)*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+161000*(G.n : ℝ)*tau G.n+12 := by
  let radial := buildStoredLocalRadialCacheFromOwners owners howner hpivots
  let P := localRadialParams G T owners.decomp
  let computed := computePreparedRuntimeThresholds P radial.val.cache.tables
  let supports := buildRuntimeNamedSupportPrelude owners howner hpivots radial.val.cache computed.val
  have hr := buildStoredLocalRadialCacheFromOwners_cost G T owners howner hpivots hlarge
  change (radial.cost : ℝ)≤ _ at hr
  have ht := computePreparedRuntimeThresholds_cost P radial.val.cache.tables
  change (computed.cost : ℝ)≤40000*(((reducedGraph G T).m : ℝ)+(G.n : ℝ)*tau (4*G.n)) at ht
  have hs := buildRuntimeNamedSupportPrelude_linear_cost (data := owners) (howner := howner) (hpivots := hpivots)
    (cache := radial.val.cache) (computed := computed.val) hlarge
  have hsR : (supports.cost : ℝ)≤200000*(G.n : ℝ)+98*((reducedGraph G T).m : ℝ)+
      52*(computed.val.prepared.arcs.length : ℝ)+2 := by exact_mod_cast hs
  have he : computed.val.prepared.arcs.length≤8*(reducedGraph G T).m+2*G.n :=
    by
      change computed.val.prepared.arcs.length≤8*(reducedGraph G T).m+2*(reducedGraph G T).n
      simpa only [computed,computePreparedRuntimeThresholds,prepareRuntimeRadialGraph] using
        enumerateStoredStateArcs_length_tight P radial.val.cache.tables
  have heR : (computed.val.prepared.arcs.length : ℝ)≤8*((reducedGraph G T).m : ℝ)+2*(G.n : ℝ) := by exact_mod_cast he
  have h4 := mul_le_mul_of_nonneg_left (tau_four_mul_le G.n) (Nat.cast_nonneg G.n : (0 : ℝ)≤ _)
  have hQ : (treeQueryOverhead : ℝ)=30 := by norm_num [treeQueryOverhead]
  rw [hQ] at hr
  have hc : ((buildStoredLocalNamedSupportsFromOwners owners howner hpivots).cost : ℝ)=
      (radial.cost : ℝ)+(computed.cost : ℝ)+(supports.cost : ℝ) := by
    simp only [buildStoredLocalNamedSupportsFromOwners,Comp.cost,List.length_append,Nat.cast_add]
    rfl
  rw [hc]
  generalize hrc : radial.cost=radialCost at hr ⊢
  generalize htc : computed.cost=thresholdCost at ht ⊢
  generalize hsc : supports.cost=supportCost at hsR ⊢
  nlinarith [(Nat.cast_nonneg G.n : (0 : ℝ)≤ _),
    (Nat.cast_nonneg (reducedGraph G T).m : (0 : ℝ)≤ _),tau_pos G.n]

theorem buildStoredLocalNamedSupportsFromOwners_sizes (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hlarge : 2*(L G.n)^4<G.n) :
    let out := (buildStoredLocalNamedSupportsFromOwners owners howner hpivots).val
    out.supportData.index.size≤2*G.n ∧ out.supportData.grid.grid.len≤216*G.n := by
  let radial := buildStoredLocalRadialCacheFromOwners owners howner hpivots
  let P := localRadialParams G T owners.decomp
  let computed := computePreparedRuntimeThresholds P radial.val.cache.tables
  let supports := buildRuntimeNamedSupportPrelude owners howner hpivots radial.val.cache computed.val
  unfold buildStoredLocalNamedSupportsFromOwners
  change supports.val.index.size≤2*G.n ∧ supports.val.grid.grid.len≤216*G.n
  have hk := buildOwnerStoredBottleneck_key_count owners howner hpivots 1
  have hindex : supports.val.index=(buildOwnerStoredBottleneck owners howner hpivots 1).val := by
    unfold supports buildRuntimeNamedSupportPrelude
    rfl
  rw [←hindex] at hk
  have hn := owners.pivots_length_le
  have hkey : supports.val.index.size≤4*(1+G.n/(L G.n)^4) := by
    have he : owners.pivotVertices.length=owners.decomp.A.card := by
      have hh : owners.pivotVertices.toFinset=owners.decomp.A := by
        ext v
        simpa only [List.mem_toFinset] using owners.pivotVertices_mem v
      rw [←hh,List.toFinset_card_of_nodup owners.pivotVertices_nodup]
    have ha := owners.decomp.A_card_le
    change owners.decomp.A.card≤2*(1+G.n/(L G.n)^4) at ha
    rw [he] at hk
    omega
  have hg := buildRuntimeNamedSupportPrelude_grid_len (data := owners) (computed := computed.val)
    (howner := howner) (hpivots := hpivots) (cache := radial.val.cache)
  change supports.val.grid.grid.len≤(26*L G.n+1)*supports.val.index.size at hg
  have hL := L_ge_one G.n
  have hL4 : L G.n≤(L G.n)^4 := Nat.le_self_pow (by decide) _
  have hprod := Nat.mul_le_mul_right ((L G.n)^4) hkey
  have hdiv := Nat.div_mul_le_self G.n ((L G.n)^4)
  have hkeyL : supports.val.index.size*L G.n≤8*G.n := by nlinarith
  constructor
  · omega
  · nlinarith

theorem buildStoredLocalTypeIPreludeFromOwners_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    ((buildStoredLocalTypeIPreludeFromOwners owners howner hpivots hmst hlarge).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+303226+
        128*((Nat.clog 2 (26*L G.n+2)+1 : ℕ) : ℝ)+
        256*(runtimeSeparateSteps G T owners : ℝ))*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+162000*(G.n : ℝ)*tau G.n+12 := by
  let source := buildStoredLocalNamedSupportsFromOwners owners howner hpivots
  have hs := buildStoredLocalNamedSupportsFromOwners_cost G T owners howner hpivots hlarge
  have hd := buildStoredLocalTypeIData_linear_cost source.val.supportData hmst hlarge
  have hsourceOwner : source.val.radial.owners=owners := rfl
  have hsourceSteps := congrArg (runtimeSeparateSteps G T) hsourceOwner
  conv at hd => rhs; rw [hsourceSteps]
  have hk := (buildStoredLocalNamedSupportsFromOwners_sizes G T owners howner hpivots hlarge).1
  change source.val.supportData.index.size≤2*G.n at hk
  have hkR : (source.val.supportData.index.size : ℝ)≤2*(G.n : ℝ) := by exact_mod_cast hk
  have ht := mul_le_mul_of_nonneg_left (tau_four_mul_le G.n) (Nat.cast_nonneg G.n : (0 : ℝ)≤ _)
  have hc : ((buildStoredLocalTypeIPreludeFromOwners owners howner hpivots hmst hlarge).cost : ℝ)=
      (source.cost : ℝ)+((buildStoredLocalTypeIData source.val.supportData hmst hlarge).cost : ℝ) := by
    simp only [buildStoredLocalTypeIPreludeFromOwners,Comp.bind_cost',Comp.pure_cost,Nat.add_zero,Nat.cast_add]
    rfl
  rw [hc]
  dsimp only [source] at hd hkR ⊢
  push_cast at hd ⊢
  nlinarith

theorem buildRuntimeLocalInnerPipelineFromOwners_cost_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    ((buildRuntimeLocalInnerPipelineFromOwners owners howner hpivots hmst hlarge).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+312000+
        128*((Nat.clog 2 (26*L G.n+2)+1 : ℕ) : ℝ)+
        258*(runtimeSeparateSteps G T owners : ℝ)+24*(Nat.clog 2 (localB G.n+2) : ℝ)+
        128*((Nat.clog 2 (runtimeSeparateSteps G T owners+3)+1 : ℕ) : ℝ))*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+162480*(G.n : ℝ)*tau G.n+12 := by
  let source := buildStoredLocalTypeIPreludeFromOwners owners howner hpivots hmst hlarge
  let inner := buildRuntimeLocalInnerData source.val.source.supportData source.val.localData hlarge
    (buildStoredLocalTypeIPreludeFromOwners_gridPresence owners howner hpivots hmst hlarge)
  have hc : (buildRuntimeLocalInnerPipelineFromOwners owners howner hpivots hmst hlarge).cost=source.cost+inner.cost := by
    simp only [buildRuntimeLocalInnerPipelineFromOwners,Comp.cost,List.length_append]
    rfl
  change (buildRuntimeLocalInnerPipelineFromOwners owners howner hpivots hmst hlarge).cost=source.cost+inner.cost at hc
  have hs := buildStoredLocalTypeIPreludeFromOwners_cost G T owners howner hpivots hmst hlarge
  change (source.cost : ℝ)≤_ at hs
  have hi := buildRuntimeLocalInnerData_linear_cost source.val.source.supportData source.val.localData
    hmst hlarge (buildStoredLocalTypeIPreludeFromOwners_gridPresence owners howner hpivots hmst hlarge)
  change (inner.cost : ℝ)≤_ at hi
  have howners : source.val.source.radial.owners=owners := rfl
  have hSteps := congrArg (runtimeSeparateSteps G T) howners
  conv at hi => rhs;rw [hSteps]
  rw [hc,Nat.cast_add]
  generalize hsourceCost : source.cost = sourceCost at hs ⊢
  generalize hinnerCost : inner.cost = innerCost at hi ⊢
  nlinarith only [hs,hi]

theorem buildRuntimeLocalForestPipelineFromOwners_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (hcutsComplete : ∀e,e∈owners.assignment.cutList ↔e∈owners.decomp.cutEdges) :
    let source := buildRuntimeLocalInnerPipelineFromOwners owners howner hpivots hmst hlarge
    let N := source.val.source.source.computed.prepared.packing.arrays.inverse.size
    let B := source.val.source.source.computed.prepared.partition.size
    let A := source.val.source.source.radial.owners.pivotVertices.length
    let C := source.val.source.source.radial.owners.assignment.cutList.length
    let K := source.val.source.source.supportData.grid.grid.len
    (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost ≤ source.cost+6*G.n+
      7*B+(123+64*(Nat.clog 2 (26*L G.n+2)+1))*N+
      (20*treeQueryOverhead+72+32*(Nat.clog 2 (26*L G.n+2)+1))*C+7*A+
      2*K+119*(2*N+C)+3*(N+A)*ufB1 (N+A)+40*(N+A)+1+
      1100*treeQueryOverhead*(3*N+A+C+1)+1061*N+192*A+192*C+6 := by
  let source := buildRuntimeLocalInnerPipelineFromOwners owners howner hpivots hmst hlarge
  let pivots := buildRuntimeJoinPivots owners
  have hcuts : ∀e∈owners.assignment.cutList,e∈owners.decomp.cutEdges := by
    intro e he
    exact (hcutsComplete e).mp he
  let global := buildRuntimeGlobalJoinForest source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  let joined := buildRuntimeLocalGlobalExpansion source.val.inner pivots.val global.val
  have hp := buildRuntimeJoinPivots_cost (data := owners)
  change pivots.cost≤6*G.n at hp
  have hN : 1≤source.val.source.source.computed.prepared.packing.arrays.inverse.size := by
    have hh := source.val.source.source.computed.prepared.packing.index
      ((localRadialParams G T owners.decomp).inNativeState ⟨0,(reducedGraph G T).n_pos⟩)
    have hhbound := hh.isLt
    omega
  have hA : pivots.val.inverse.size=owners.pivotVertices.length := by
    simpa only [Array.length_toList] using congrArg List.length pivots.val.inverse_eq
  have he := buildRuntimeGlobalJoinEvents_cost source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  have hf := buildRuntimeGlobalJoinForest_cost source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val (by omega)
  change global.cost≤_ at hf
  have hl := buildRuntimeGlobalJoinForest_records_length (packing := pivots.val)
    source.val.source.localData owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  change global.val.forest.records.length≤_ at hl
  have hj := buildRuntimeLocalGlobalExpansion_cost source.val.inner pivots.val global.val
  change joined.cost≤_ at hj
  have hcost : (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost=
      source.cost+pivots.cost+global.cost+joined.cost := by
    simp only [buildRuntimeLocalForestPipelineFromOwners,Comp.cost,List.length_append]
    change source.cost+pivots.cost+global.cost+joined.cost=_
    rfl
  change _≤_
  rw [hcost]
  have hsourceOwner : source.val.source.source.radial.owners=owners := rfl
  have hsourcePivots := congrArg (fun data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) =>data.pivotVertices.length) hsourceOwner
  have hsourceCuts := congrArg (fun data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) =>data.assignment.cutList.length) hsourceOwner
  conv => rhs; rw [hsourcePivots,hsourceCuts]
  generalize hevent : (buildRuntimeGlobalJoinEvents source.val.source.source.supportData
    source.val.source.localData pivots.val owners.assignment.cutList hcuts hmst hlarge
    source.val.inner.global.val).cost = eventCost at he hf
  generalize hrecords : global.val.forest.records.length = recordCount at hl hj
  conv at he => rhs; rw [hA]
  conv at hf => rhs; rw [hA]
  conv at hj => rhs; rw [hA]
  dsimp only [source] at hp he hf hl hj ⊢
  nlinarith

theorem buildRuntimeLocalForestPipelineFromOwners_linear_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (hcutsComplete : ∀e,e∈owners.assignment.cutList ↔e∈owners.decomp.cutEdges) :
    ((buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+823000+
        416*((Nat.clog 2 (26*L G.n+2)+1 : ℕ) : ℝ)+
        258*(runtimeSeparateSteps G T owners : ℝ)+24*(Nat.clog 2 (localB G.n+2) : ℝ)+
        128*((Nat.clog 2 (runtimeSeparateSteps G T owners+3)+1 : ℕ) : ℝ))*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+162780*(G.n : ℝ)*tau G.n+12 := by
  let source := buildRuntimeLocalInnerPipelineFromOwners owners howner hpivots hmst hlarge
  let N := source.val.source.source.computed.prepared.packing.arrays.inverse.size
  let B := source.val.source.source.computed.prepared.partition.size
  let A := owners.pivotVertices.length
  let C := owners.assignment.cutList.length
  let K := source.val.source.source.supportData.grid.grid.len
  let q := Nat.clog 2 (26*L G.n+2)+1
  have hnamed : source.val.source.source=(buildStoredLocalNamedSupportsFromOwners owners howner hpivots).val := by
    unfold source buildRuntimeLocalInnerPipelineFromOwners buildStoredLocalTypeIPreludeFromOwners
    simp only [Comp.bind_val',Comp.pure_val]
  have hN : N≤4*G.n := source.val.source.source.computed.prepared.packed_size_le
  have hB : B≤N := source.val.source.source.computed.prepared.blocks_le_packed
  have hA : A≤G.n := owners.pivots_length_le
  have hC : C≤G.n := owners.cuts_length_le
  have hK : K≤216*G.n := by
    dsimp only [K]
    rw [hnamed]
    exact (buildStoredLocalNamedSupportsFromOwners_sizes G T owners howner hpivots hlarge).2
  have hc := buildRuntimeLocalForestPipelineFromOwners_cost G T owners howner hpivots hmst hlarge hcutsComplete
  change (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost ≤ source.cost+6*G.n+
    7*B+(123+64*q)*N+(20*treeQueryOverhead+72+32*q)*C+7*A+2*K+119*(2*N+C)+
    3*(N+A)*ufB1 (N+A)+40*(N+A)+1+1100*treeQueryOverhead*(3*N+A+C+1)+
    1061*N+192*A+192*C+6 at hc
  have hQ : treeQueryOverhead=30 := by norm_num [treeQueryOverhead]
  rw [hQ] at hc
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at hc
  have hc' : (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost ≤ source.cost+
    (6*G.n+7*B+(123+64*q)*N+(672+32*q)*C+7*A+2*K+119*(2*N+C)+
    3*(N+A)*ufB1 (N+A)+40*(N+A)+1+33000*(3*N+A+C+1)+1061*N+192*A+192*C+6) := by
    omega
  have hcR : ((buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost : ℝ)≤(source.cost : ℝ)+
    ((6*G.n+7*B+(123+64*q)*N+(672+32*q)*C+7*A+2*K+119*(2*N+C)+
    3*(N+A)*ufB1 (N+A)+40*(N+A)+1+33000*(3*N+A+C+1)+1061*N+192*A+192*C+6 : ℕ) : ℝ) := by
    exact_mod_cast hc'
  have hw := localGlobalWork_le G.n N B A C K q G.n_pos hN hB hA hC hK
  have hs := buildRuntimeLocalInnerPipelineFromOwners_cost_le G T owners howner hpivots hmst hlarge
  change (source.cost : ℝ)≤_ at hs
  dsimp only [q] at hw
  generalize hpCost : (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost = pipelineCost at hcR ⊢
  generalize hsCost : source.cost = sourceCost at hs hcR
  nlinarith only [hcR,hw,hs]

theorem buildRuntimeLocalForestPipelineFromOwners_cost_sharp (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (hcutsComplete : ∀e,e∈owners.assignment.cutList ↔e∈owners.decomp.cutEdges) :
    ((buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost : ℝ)≤
      42000*(G.m : ℝ)+1100000*(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4))) := by
  let c := Nat.clog 2 (L G.n+2)
  let S := runtimeSeparateSteps G T owners
  let q := Nat.clog 2 (26*L G.n+2)+1
  let b := Nat.clog 2 (localB G.n+2)
  let s := Nat.clog 2 (S+3)+1
  let k := localLogK (localB G.n)
  let ll := 1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4))
  have hc := buildRuntimeLocalForestPipelineFromOwners_linear_cost G T owners howner hpivots hmst hlarge hcutsComplete
  change ((buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost : ℝ)≤
    (40*(k : ℝ)+823000+416*(q : ℝ)+258*(S : ℝ)+24*(b : ℝ)+128*(s : ℝ))*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+162780*(G.n : ℝ)*tau G.n+12 at hc
  have hk : k≤5+4*c := by have h := localLogK_le_clog_L G.n;dsimp only [k,c];omega
  have hq : q≤6+c := clog_narrow_local_le G.n
  have hb : b≤1+4*c := by have h := clog_localB_le G;dsimp only [b,c];omega
  have hS : S≤15+12*c := by
    have h := runtimeSeparateSteps_le G T owners
    change S≤12+3*b at h
    omega
  have hs : s≤19+12*c := by
    have h := clog_two_le_self (S+3)
    dsimp only [s]
    omega
  have hkR : (k : ℝ)≤5+4*(c : ℝ) := by exact_mod_cast hk
  have hqR : (q : ℝ)≤6+(c : ℝ) := by exact_mod_cast hq
  have hbR : (b : ℝ)≤1+4*(c : ℝ) := by exact_mod_cast hb
  have hSR : (S : ℝ)≤15+12*(c : ℝ) := by exact_mod_cast hS
  have hsR : (s : ℝ)≤19+12*(c : ℝ) := by exact_mod_cast hs
  have hcoeff : 40*(k : ℝ)+823000+416*(q : ℝ)+258*(S : ℝ)+24*(b : ℝ)+128*(s : ℝ)≤
      835000+5500*(c : ℝ) := by nlinarith only [hkR,hqR,hbR,hSR,hsR,(Nat.cast_nonneg c : (0 : ℝ)≤ _)]
  have hn0 : (0 : ℝ)≤G.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ)≤G.n := by exact_mod_cast G.n_pos
  have hcoeffN := mul_le_mul_of_nonneg_right hcoeff hn0
  have hclog := mul_le_mul_of_nonneg_left (clog_L_le_four_loglog G.n) hn0
  have htau := mul_le_mul_of_nonneg_left (tau_le_four_loglog G.n) hn0
  have hll := mul_le_mul_of_nonneg_left (one_add_loglog_ge_two G.n) hn0
  have hm : (reducedGraph G T).m≤G.m := by
    change (reducedEdgeList G T).length≤G.m
    calc (reducedEdgeList G T).length≤(List.finRange G.m).length := List.length_filter_le _ _
         _ = G.m := List.length_finRange
  have hmR : ((reducedGraph G T).m : ℝ)≤(G.m : ℝ) := by exact_mod_cast hm
  dsimp only [c,ll] at hcoeffN ⊢
  generalize hpCost : (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost = pipelineCost at hc ⊢
  nlinarith only [hc,hcoeffN,hclog,htau,hll,hmR,hn1,(Nat.cast_nonneg G.m : (0 : ℝ)≤ _)]
theorem buildRuntimeLocalForestPipelineFromOwners_cost_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,owners.assignment.owner v=owners.decomp.owner v)
    (hpivots : ∀v,v∈owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (hcutsComplete : ∀e,e∈owners.assignment.cutList ↔e∈owners.decomp.cutEdges) :
    ((buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost : ℝ)≤
      1400000*((G.m : ℝ)+(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4)))) := by
  have hc := buildRuntimeLocalForestPipelineFromOwners_cost_sharp G T owners howner hpivots hmst hlarge hcutsComplete
  have hll := one_add_loglog_ge_two G.n
  generalize hcost : (buildRuntimeLocalForestPipelineFromOwners owners howner hpivots hmst hlarge hcutsComplete).cost = cost at hc ⊢
  nlinarith only [hc,hll,(Nat.cast_nonneg G.m : (0 : ℝ)≤ _),(Nat.cast_nonneg G.n : (0 : ℝ)≤ _)]

end SSSP.Local
