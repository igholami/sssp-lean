import SSSP.Local.RuntimeMiddleJoinSources
import SSSP.Local.GridClassificationCounts

/-! Significant middle events are classified on their actual per-block
separate grids. Finite integer keys preserve each block's rounded-height order;
original edge records remain attached for connectivity proofs. -/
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

structure RuntimeMiddleJoinEvent where
  original : (B : Fin computed.prepared.partition.size)×RuntimeMiddleJoinSource p prelude B
  classID : Fin (runtimeSeparateSteps G T data+1)
  lower : ℝ
  lower_pos : 0<lower
  lower_le : lower≤original.2.weight
  upper_lt : original.2.weight<2*lower
  grid_class : ∀grid,prelude.separate original.1=some grid →
    ∃hi : classID.val<grid.grid.len,lower=grid.grid.base ⟨classID.val,hi⟩
  unaligned : (prelude.cutoffs.2 original.1).classID=none
  grid_present : (prelude.separate original.1).isSome=true

noncomputable def classifyRuntimeMiddleJoin (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (source : RuntimeMiddleJoinSource p prelude B) :
    Comp (RuntimeMiddleJoinEvent p prelude) := by
  let fields := Comp.emitN .arrayRead 4 source
  let input : WindowedJoinRecord grid.grid computed.prepared.packing.arrays.inverse.size := {
    original:=(fields.val.source,fields.val.target,fields.val.weight)
    lo:=0
    hi:=grid.grid.len
    coverage:=by
      have habove : (prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w source.edge := by
        rw [←source.weight_eq]
        exact source.above
      obtain ⟨i,hl,hu⟩ := runtimeSeparateEdge_coverage p hlarge prelude B unaligned grid source.edge habove
      rw [←source.weight_eq] at hl hu
      exact ⟨i,hl,hu,Nat.zero_le _,Nat.le_of_lt i.isLt⟩ }
  let classified := classifyWindowedJoinRecord grid.grid input
  let key := Comp.emit .arrayRead classified.val.val.classID
  let lower := Comp.emit .arrayRead classified.val.val.lower
  let classID : Fin (runtimeSeparateSteps G T data+1) := ⟨key.val.val,key.val.isLt.trans_le grid.size_le⟩
  let stored := Comp.emitN .arrayWrite 7
    ((⟨B,fields.val⟩ : (B : Fin computed.prepared.partition.size)×RuntimeMiddleJoinSource p prelude B),classID,lower.val)
  exact {
    val:={
      original:=stored.val.1
      classID:=stored.val.2.1
      lower:=stored.val.2.2
      lower_pos:=by
        change 0<classified.val.val.lower
        rw [classified.val.val.lower_eq]
        exact grid.grid.base_pos _
      lower_le:=classified.val.val.lower_le
      upper_lt:=classified.val.val.upper_lt
      grid_class:=by
        intro actual hactual
        have he : actual=grid := Option.some.inj (hactual.symm.trans hgrid)
        subst actual
        refine ⟨classified.val.val.classID.isLt,?_⟩
        exact classified.val.val.lower_eq
      unaligned:=unaligned
      grid_present:=by change (prelude.separate B).isSome=true;rw [hgrid];rfl }
    trace:=fields.trace++classified.trace++key.trace++lower.trace++stored.trace }

@[simp] theorem classifyRuntimeMiddleJoin_original (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (source : RuntimeMiddleJoinSource p prelude B) :
    (classifyRuntimeMiddleJoin p prelude hlarge B unaligned grid hgrid source).val.original=⟨B,source⟩ :=rfl

 theorem classifyRuntimeMiddleJoin_cost (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (source : RuntimeMiddleJoinSource p prelude B) :
    (classifyRuntimeMiddleJoin p prelude hlarge B unaligned grid hgrid source).cost≤
      40+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1) := by
  have hlog := Nat.clog_mono_right 2
    (show grid.grid.len+2≤runtimeSeparateSteps G T data+3 by have hh:=grid.size_le;omega)
  unfold classifyRuntimeMiddleJoin
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,
    List.length_cons,List.length_nil,List.length_replicate]
  have hc : ∀input : WindowedJoinRecord grid.grid computed.prepared.packing.arrays.inverse.size,
      input.lo=0 →input.hi=grid.grid.len →
      (classifyWindowedJoinRecord grid.grid input).trace.length≤27+32*(Nat.clog 2 (grid.grid.len+2)+1) := by
    intro input hl hu
    have hh := classifyWindowedJoinRecord_cost grid.grid input
    simpa only [hl,hu,Nat.sub_zero,Comp.cost] using hh
  calc
    _ ≤4+(27+32*(Nat.clog 2 (grid.grid.len+2)+1))+1+1+7 := by
      gcongr
      exact hc _ rfl rfl
    _ ≤_ := by omega

noncomputable def classifyRuntimeMiddleJoinList (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) :
    List (RuntimeMiddleJoinSource p prelude B) →Comp (List (RuntimeMiddleJoinEvent p prelude))
  | [] =>Comp.pure []
  | source::rest =>Comp.bind (classifyRuntimeMiddleJoin p prelude hlarge B unaligned grid hgrid source) fun current =>
      Comp.bind (classifyRuntimeMiddleJoinList hlarge B unaligned grid hgrid rest) fun tail =>
        Comp.emit .arrayWrite (current::tail)

@[simp] theorem classifyRuntimeMiddleJoinList_originals (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (sources : List (RuntimeMiddleJoinSource p prelude B)) :
    (classifyRuntimeMiddleJoinList p prelude hlarge B unaligned grid hgrid sources).val.map RuntimeMiddleJoinEvent.original=
      sources.map (fun source =>⟨B,source⟩) := by
  induction sources with
  | nil =>rfl
  | cons source rest ih =>
    simp only [classifyRuntimeMiddleJoinList,Comp.bind_val',Comp.emit_val,List.map_cons,
      classifyRuntimeMiddleJoin_original,ih]

 theorem classifyRuntimeMiddleJoinList_cost (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (sources : List (RuntimeMiddleJoinSource p prelude B)) :
    (classifyRuntimeMiddleJoinList p prelude hlarge B unaligned grid hgrid sources).cost≤
      (41+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1))*sources.length := by
  induction sources with
  | nil =>rfl
  | cons source rest ih =>
    have hc := classifyRuntimeMiddleJoin_cost p prelude hlarge B unaligned grid hgrid source
    simp only [classifyRuntimeMiddleJoinList,Comp.bind_cost',Comp.emit_cost,List.length_cons]
    nlinarith

end SSSP.Local
