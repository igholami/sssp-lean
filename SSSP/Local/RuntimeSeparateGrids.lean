import SSSP.Local.StoredLocalCutoffs
import SSSP.Local.StoredSeparateGrid
import SSSP.Primitives.WordClog

/-! Materialize separate grids only for actual nonsingleton unaligned runtime
blocks. The starting scale, finite cap and alignment classification are all
read from the retained caches produced by the local source construction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

def runtimeSeparateSteps (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (_data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) : ℕ :=
  12+3*Nat.clog 2 (localB G.n+2)

/-- The separate grid uses the proved cubic upper envelope. Its length is
computed from the retained owner block-size register, with no native logarithm
or polynomial evaluation on the operational path. -/
@[inline] noncomputable def buildRuntimeSeparateSteps : Comp ℕ :=
  Comp.bind (Comp.emit .wordAdd (data.decomp.blockSizeWord+2)) fun argument =>
  Comp.bind (Comp.invoke fun _=>wordClog argument) fun width =>
  Comp.bind (Comp.emit .wordAdd (width+width)) fun twice =>
  Comp.bind (Comp.emit .wordAdd (twice+width)) fun triple =>
    Comp.emit .wordAdd (triple+12)

 theorem buildRuntimeSeparateSteps_val :
    (buildRuntimeSeparateSteps (data:=data)).val=runtimeSeparateSteps G T data :=by
  simp only [buildRuntimeSeparateSteps,Comp.bind_val',Comp.emit_val,Comp.invoke_val,wordClog_correct,
    data.decomp.blockSizeWord_eq,runtimeSeparateSteps]
  omega

 theorem buildRuntimeSeparateSteps_cost :
    (buildRuntimeSeparateSteps (data:=data)).cost≤8*Nat.clog 2 (localB G.n+2)+9 :=by
  have bound:=wordClog_cost (localB G.n+2)
  simp only [buildRuntimeSeparateSteps,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.invoke_cost,
    data.decomp.blockSizeWord_eq]
  omega

private noncomputable def transportSeparateStepRun {a b : ℕ} (equal : a=b)
    (scale : ℝ) (positive : 0<scale) (cap : Option ℝ)
    (run : Comp (StoredSeparateGrid a scale cap)) : Comp (StoredSeparateGrid b scale cap) :=equal ▸run

theorem transportSeparateStepRun_eq {a b : ℕ} (equal : a=b)
    (scale : ℝ) (positive : 0<scale) (cap : Option ℝ) :
    transportSeparateStepRun equal scale positive cap (buildStoredSeparateGrid a scale positive cap)=
      buildStoredSeparateGrid b scale positive cap :=by
  subst b
  rfl

abbrev RuntimeSeparateCap (p : RuntimeNamedSupportPrelude G T data computed)
    (B : Fin computed.prepared.partition.size) :=(p.blockNames B).map (fun record =>record.2.2)

abbrev RuntimeSeparateGrid (p : RuntimeNamedSupportPrelude G T data computed)
    (B : Fin computed.prepared.partition.size) :=
  Option (StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))

theorem storedRuntimeBlockScale_pos (p : RuntimeNamedSupportPrelude G T data computed)
    (B : Fin computed.prepared.partition.size) (hns : 2≤(computed.trees B).block.graph.n) :
    0<(p.scales B).val :=by
  have hns' : 2≤blockSize (localRadialParams G T data.decomp)
      (computed.prepared.partition.canonicalEquiv B) :=by
    rw [←RuntimeNamedSupportPrelude.stored_block_size (computed:=computed) B]
    exact hns
  let P:=localRadialParams G T data.decomp
  let C:=computed.prepared.partition.canonicalEquiv B
  let z:=(blockStates_nonempty P C).choose
  have hz : P.blockOf z=C :=(Finset.mem_filter.mp (blockStates_nonempty P C).choose_spec).2
  rw [(p.scales B).property,blockScale_eq_stateBlockScale G T data.decomp _ hz]
  exact (stateBlockScale_bounds G T data.decomp (nonsingleton_block_pos G T data.decomp hns' hz)).1

noncomputable def buildRuntimeSeparateGrid (p : RuntimeNamedSupportPrelude G T data computed)
    {mask : RuntimeAlignmentMask p} (B : Fin computed.prepared.partition.size)
    (cutoff : StoredLocalCutoff p mask B) : Comp (RuntimeSeparateGrid p B) :=by
  let count:=Comp.emit .arrayRead (computed.trees B).block.graph.n
  let ns:=Comp.emit .wordCmp (decide (2≤count.val))
  let classID:=Comp.emit .arrayRead cutoff.classID
  let absent:=Comp.emit .wordCmp classID.val.isNone
  let active:=Comp.emit .wordBit (ns.val&&absent.val)
  let branch:=Comp.emit .branch active.val
  let run : Comp (RuntimeSeparateGrid p B) :=if ha : branch.val=true then by
      have hns : 2≤(computed.trees B).block.graph.n :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
      have hscale : 0<(p.scales B).val :=storedRuntimeBlockScale_pos p B hns
      let scale:=Comp.emit .arrayRead (p.scales B).val
      let name:=Comp.emit .arrayRead (p.blockNames B)
      let cap:=Comp.emit .arrayRead (name.val.map (fun record =>record.2.2))
      let steps:=Comp.invoke fun _=>buildRuntimeSeparateSteps (data:=data)
      let grid:=Comp.invoke fun _=>transportSeparateStepRun (buildRuntimeSeparateSteps_val (data:=data)) scale.val hscale cap.val
        (buildStoredSeparateGrid steps.val scale.val hscale cap.val)
      let stored:=Comp.emit .arrayWrite (some grid.val)
      exact {val:=stored.val,trace:=scale.trace++name.trace++cap.trace++steps.trace++grid.trace++stored.trace}
    else by
      let stored:=Comp.emit .arrayWrite (none : Option (StoredSeparateGrid (runtimeSeparateSteps G T data)
        (p.scales B).val (RuntimeSeparateCap p B)))
      exact {val:=stored.val,trace:=stored.trace}
  exact {val:=run.val,trace:=count.trace++ns.trace++classID.trace++absent.trace++active.trace++branch.trace++run.trace}

theorem buildRuntimeSeparateGrid_present (p : RuntimeNamedSupportPrelude G T data computed)
    {mask : RuntimeAlignmentMask p} (B : Fin computed.prepared.partition.size)
    (cutoff : StoredLocalCutoff p mask B) :
    (buildRuntimeSeparateGrid p B cutoff).val.isSome=
      (decide (2≤(computed.trees B).block.graph.n)&&cutoff.classID.isNone) :=by
  unfold buildRuntimeSeparateGrid
  dsimp only [Comp.emit_val]
  split
  · rename_i ha
    exact ha.symm
  · rename_i ha
    exact (Bool.eq_false_iff.mpr ha).symm

 theorem buildRuntimeSeparateGrid_cost (p : RuntimeNamedSupportPrelude G T data computed)
    {mask : RuntimeAlignmentMask p} (B : Fin computed.prepared.partition.size)
    (cutoff : StoredLocalCutoff p mask B) :
    (buildRuntimeSeparateGrid p B cutoff).cost≤130+64*runtimeSeparateSteps G T data :=by
  have stepCost:=buildRuntimeSeparateSteps_cost (data:=data)
  unfold buildRuntimeSeparateGrid
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · rename_i ha
    have hns : 2≤(computed.trees B).block.graph.n :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
    have hscale : 0<(p.scales B).val :=storedRuntimeBlockScale_pos p B hns
    simp only [Comp.invoke_val,Comp.invoke_trace,transportSeparateStepRun_eq,List.length_append,List.length_cons,List.length_nil]
    have hg:=buildStoredSeparateGrid_cost_sharp (runtimeSeparateSteps G T data) (p.scales B).val hscale (RuntimeSeparateCap p B)
    change (buildStoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val hscale
      (RuntimeSeparateCap p B)).trace.length≤_ at hg
    simp only [RuntimeSeparateCap] at hg
    change (buildRuntimeSeparateSteps (data:=data)).trace.length≤_ at stepCost
    unfold runtimeSeparateSteps at hg ⊢
    omega
  · simp only [List.length_cons,List.length_nil]
    omega

noncomputable def buildRuntimeSeparateGrids (p : RuntimeNamedSupportPrelude G T data computed)
    (mask : RuntimeAlignmentMask p) (cutoffs : ∀B,StoredLocalCutoff p mask B) :
    Comp (∀B,RuntimeSeparateGrid p B) :=
  buildDependentTable (fun B=>buildRuntimeSeparateGrid p B (cutoffs B))


theorem buildRuntimeSeparateGrids_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (mask : RuntimeAlignmentMask p) (cutoffs : ∀B,StoredLocalCutoff p mask B) :
    (buildRuntimeSeparateGrids p mask cutoffs).cost≤
      (132+64*runtimeSeparateSteps G T data)*computed.prepared.partition.size :=by
  unfold buildRuntimeSeparateGrids
  rw [buildDependentTable_cost]
  have hg : ∀vs : List (Fin computed.prepared.partition.size),
      (vs.map (fun B=>(buildRuntimeSeparateGrid p B (cutoffs B)).cost)).sum≤
        (130+64*runtimeSeparateSteps G T data)*vs.length :=by
    intro vs
    induction vs with
    | nil =>rfl
    | cons B rest ih =>
      have hb:=buildRuntimeSeparateGrid_cost p B (cutoffs B)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have hs:=hg (List.finRange computed.prepared.partition.size)
  rw [List.length_finRange] at hs
  nlinarith


theorem runtimeSeparateSteps_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    runtimeSeparateSteps G T data≤12+3*Nat.clog 2 (localB G.n+2) :=by
  rfl

end SSSP.Local
