import SSSP.Local.RuntimeMiddleJoinClasses

/-! Cache and concatenate actual unaligned middle-block events. The retained
cutoff class and separate-grid option control the executable branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] runtimeSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
    (hlarge : 2*(L G.n)^4<G.n)

noncomputable def buildRuntimeMiddleActiveEvents (B : Fin computed.prepared.partition.size)
    (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) : Comp (List (RuntimeMiddleJoinEvent p prelude)) :=
  (Comp.emit .arrayRead (computed.trees B).selected).bindWith fun selected hselected =>
    Comp.bind (readRuntimeMiddleJoinSources p prelude B selected (by
      intro e he
      rw [hselected] at he
      exact he))
      (classifyRuntimeMiddleJoinList p prelude hlarge B unaligned grid hgrid)

 theorem buildRuntimeMiddleActiveEvents_length (B : Fin computed.prepared.partition.size)
    (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) :
    (buildRuntimeMiddleActiveEvents p prelude hlarge B unaligned grid hgrid).val.length≤(computed.trees B).selected.length := by
  have hh := congrArg List.length (classifyRuntimeMiddleJoinList_originals p prelude hlarge B unaligned grid hgrid
    (readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h =>h)).val)
  simp only [List.length_map] at hh
  simp only [buildRuntimeMiddleActiveEvents,Comp.bindWith_val,Comp.bind_val',Comp.emit_val]
  rw [hh]
  exact readRuntimeMiddleJoinSources_length p prelude B _ _

 theorem buildRuntimeMiddleActiveEvents_cost (B : Fin computed.prepared.partition.size)
    (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) :
    (buildRuntimeMiddleActiveEvents p prelude hlarge B unaligned grid hgrid).cost≤
      1+(56+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1))*(computed.trees B).selected.length := by
  let sources := readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h =>h)
  have hs := readRuntimeMiddleJoinSources_cost p prelude B (computed.trees B).selected (fun _ h =>h)
  have hl := readRuntimeMiddleJoinSources_length p prelude B (computed.trees B).selected (fun _ h =>h)
  have hc := classifyRuntimeMiddleJoinList_cost p prelude hlarge B unaligned grid hgrid sources.val
  have hm := Nat.mul_le_mul_left (41+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1)) hl
  simp only [buildRuntimeMiddleActiveEvents,Comp.bindWith_cost,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  change 1+(sources.cost+_)≤_
  change sources.cost≤_ at hs
  change sources.val.length≤_ at hl
  nlinarith

noncomputable def buildRuntimeMiddleBlockEvents (B : Fin computed.prepared.partition.size) :
    Comp (List (RuntimeMiddleJoinEvent p prelude)) := by
  let cutoffClass := Comp.emit .arrayRead (prelude.cutoffs.2 B).classID
  let cutoffBranch := Comp.emit .branch cutoffClass.val
  let run : Comp (List (RuntimeMiddleJoinEvent p prelude)) := match hc : cutoffBranch.val with
    | some _ =>Comp.pure []
    | none =>by
      have unaligned : (prelude.cutoffs.2 B).classID=none :=hc
      let gridRead := Comp.emit .arrayRead (prelude.separate B)
      let gridBranch := Comp.emit .branch gridRead.val
      let active : Comp (List (RuntimeMiddleJoinEvent p prelude)) := match hg : gridBranch.val with
        | none =>Comp.pure []
        | some grid =>buildRuntimeMiddleActiveEvents p prelude hlarge B unaligned grid hg
      exact {val:=active.val,trace:=gridRead.trace++gridBranch.trace++active.trace}
  exact {val:=run.val,trace:=cutoffClass.trace++cutoffBranch.trace++run.trace}

 theorem buildRuntimeMiddleBlockEvents_length (B : Fin computed.prepared.partition.size) :
    (buildRuntimeMiddleBlockEvents p prelude hlarge B).val.length≤(computed.trees B).selected.length := by
  unfold buildRuntimeMiddleBlockEvents
  simp only [Comp.emit_val]
  split
  · simp only [Comp.pure_val,List.length_nil];exact Nat.zero_le _
  · split
    · simp only [Comp.pure_val,List.length_nil];exact Nat.zero_le _
    · exact buildRuntimeMiddleActiveEvents_length p prelude hlarge B _ _ _

 theorem buildRuntimeMiddleBlockEvents_cost (B : Fin computed.prepared.partition.size) :
    (buildRuntimeMiddleBlockEvents p prelude hlarge B).cost≤
      5+(56+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1))*(computed.trees B).selected.length := by
  unfold buildRuntimeMiddleBlockEvents
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · change 1+1+0≤_;omega
  · split
    · change 1+1+(1+1+0)≤_;omega
    · rename_i hc grid hg
      have h := buildRuntimeMiddleActiveEvents_cost p prelude hlarge B hc grid hg
      simp only [List.length_append,List.length_cons,List.length_nil]
      change 1+1+(1+1+(buildRuntimeMiddleActiveEvents p prelude hlarge B hc grid hg).cost)≤_
      omega

noncomputable def appendRuntimeMiddleJoinEvents :
    List (RuntimeMiddleJoinEvent p prelude) →List (RuntimeMiddleJoinEvent p prelude) →
      Comp (List (RuntimeMiddleJoinEvent p prelude))
  | [],tail =>Comp.pure tail
  | event::rest,tail =>Comp.bind (Comp.emit .arrayRead event) fun current =>
      Comp.bind (appendRuntimeMiddleJoinEvents rest tail) fun suffix =>Comp.emit .arrayWrite (current::suffix)

@[simp] theorem appendRuntimeMiddleJoinEvents_val (front tail : List (RuntimeMiddleJoinEvent p prelude)) :
    (appendRuntimeMiddleJoinEvents p prelude front tail).val=front++tail := by
  induction front with
  | nil =>rfl
  | cons event rest ih =>simp only [appendRuntimeMiddleJoinEvents,Comp.bind_val',Comp.emit_val,ih,List.cons_append]

@[simp] theorem appendRuntimeMiddleJoinEvents_cost (front tail : List (RuntimeMiddleJoinEvent p prelude)) :
    (appendRuntimeMiddleJoinEvents p prelude front tail).cost=2*front.length := by
  induction front with
  | nil =>rfl
  | cons event rest ih =>
    simp only [appendRuntimeMiddleJoinEvents,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

noncomputable def readRuntimeMiddleJoinCache
    (cache : Fin computed.prepared.partition.size→List (RuntimeMiddleJoinEvent p prelude)) :
    List (Fin computed.prepared.partition.size) →Comp (List (RuntimeMiddleJoinEvent p prelude))
  | [] =>Comp.pure []
  | B::rest =>Comp.bind (Comp.emit .arrayRead (cache B)) fun current =>
      Comp.bind (readRuntimeMiddleJoinCache cache rest) fun tail =>appendRuntimeMiddleJoinEvents p prelude current tail

@[simp] theorem readRuntimeMiddleJoinCache_val
    (cache : Fin computed.prepared.partition.size→List (RuntimeMiddleJoinEvent p prelude))
    (blocks : List (Fin computed.prepared.partition.size)) :
    (readRuntimeMiddleJoinCache p prelude cache blocks).val=blocks.flatMap cache := by
  induction blocks with
  | nil =>rfl
  | cons B rest ih =>simp only [readRuntimeMiddleJoinCache,Comp.bind_val',Comp.emit_val,
      appendRuntimeMiddleJoinEvents_val,ih,List.flatMap_cons]

 theorem readRuntimeMiddleJoinCache_cost
    (cache : Fin computed.prepared.partition.size→List (RuntimeMiddleJoinEvent p prelude))
    (blocks : List (Fin computed.prepared.partition.size)) :
    (readRuntimeMiddleJoinCache p prelude cache blocks).cost=
      blocks.length+2*(blocks.map (fun B =>(cache B).length)).sum := by
  induction blocks with
  | nil =>rfl
  | cons B rest ih =>
    simp only [readRuntimeMiddleJoinCache,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      appendRuntimeMiddleJoinEvents_cost,ih,List.map_cons,List.sum_cons,List.length_cons]
    omega

structure RuntimeMiddleJoinStream where
  cache : Fin computed.prepared.partition.size→List (RuntimeMiddleJoinEvent p prelude)
  events : List (RuntimeMiddleJoinEvent p prelude)
  cache_eq : ∀B,cache B=(buildRuntimeMiddleBlockEvents p prelude hlarge B).val
  events_eq : events=(List.finRange _).flatMap cache

noncomputable def buildRuntimeMiddleJoinStream : Comp (RuntimeMiddleJoinStream p prelude hlarge) :=
  let cache := buildDependentTable (buildRuntimeMiddleBlockEvents p prelude hlarge)
  let events := readRuntimeMiddleJoinCache p prelude cache.val (List.finRange _)
  {val:=⟨cache.val,events.val,buildDependentTable_val _,readRuntimeMiddleJoinCache_val p prelude _ _⟩,
    trace:=cache.trace++events.trace}

end SSSP.Local
