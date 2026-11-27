import SSSP.Local.ComputedRuntimeThresholds
import SSSP.Local.RuntimeJoinPacking
import SSSP.Local.RuntimeJoinForest
import SSSP.Local.RuntimeJoinPositivity

/-! Complete stored-input reconstruction: scalar/flag/shell arrays and actual
owner pivot/cut lists feed the returned state packing, thresholds, selected MST
events, and rooted merge forest. Public shell preparation remains separate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (pivots : List (Fin G.n)) (hn : pivots.Nodup) (hp : ∀v,v∈pivots ↔ v∈D.A)

structure RuntimeLocalReconstruction where
  computed : ComputedRuntimeThresholds (localRadialParams G T D)
  joinPacking : RuntimeJoinPacking G T D computed.prepared.packing.index pivots hn hp
  result : RecordedJoinForest (computed.prepared.packing.arrays.inverse.size+joinPacking.pivotArrays.inverse.size)
  records_positive : ∀r∈result.records,0<r.2.2
  scc : ∀(W : ℝ),0≤W → ∀x y,
    forestBottleneckValue result.forest result.merges.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords result.records).val)
      (joinPacking.index (.inl x)) (joinPacking.index (.inl y))≤(W:WithTop ℝ) ↔
      DirThresholdSCC G T D (fun w=>w≤W) x y

noncomputable def reconstructRuntimeLocal (hmst : T.IsMST)
    (tables : StoredRadialTables (localRadialParams G T D))
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    Comp (RuntimeLocalReconstruction G T D pivots hn hp) :=
  Comp.bind (computePreparedRuntimeThresholds (localRadialParams G T D) tables) fun computed => by
  let P := localRadialParams G T D
  let prepared := computed.prepared
  let join := buildRuntimeJoinPacking G T D prepared.packing.index pivots hn hp
  let states := decodeStateCopies P prepared.packing.copies
  let bundle : Comp ((∀B,RuntimeSelectedTreeBlock P prepared.packing.index prepared.partition prepared.arcs B) ×
      LocalPropagationTables P) := ⟨(computed.trees,computed.values),[]⟩
  let records := buildRuntimeJoinRecords G T D prepared.packing.index prepared.partition prepared.arcs
    join.val.index bundle states.val cuts
  let forest := buildRecordedJoinForest records
  let output : RuntimeLocalReconstruction G T D pivots hn hp := {
    computed := computed
    joinPacking := join.val
    result := forest.val
    records_positive := runtimeJoinRecords_positive G T D prepared.packing.index prepared.partition prepared.arcs
      prepared.arcs_complete join.val.index bundle states.val
      (decodeStateCopies_complete P prepared.packing.copies) cuts hc
    scc := runtimeRecordedJoinForest_scc G T D prepared.packing.index prepared.partition prepared.arcs
      prepared.arcs_complete hmst join.val.index bundle states.val
      (decodeStateCopies_complete P prepared.packing.copies) cuts hc
  }
  exact ⟨output,join.trace++states.trace++forest.trace⟩

namespace RuntimeLocalReconstruction
variable {G T D pivots hn hp} (output : RuntimeLocalReconstruction G T D pivots hn hp)

 noncomputable def terminal (s : Fin output.computed.prepared.packing.arrays.inverse.size) :=
  enumeratedKruskalLeaf (sortLocalJoinRecords output.result.records).val
    (output.joinPacking.index (.inl (output.computed.prepared.packing.index.symm s)))

 theorem terminal_injective : Function.Injective output.terminal := by
  intro s t h
  have h1 := (enumeratedKruskalLeaf_injective _ h)
  have h2 := output.joinPacking.index.injective h1
  exact output.computed.prepared.packing.index.symm.injective (Sum.inl.inj h2)

end RuntimeLocalReconstruction
end SSSP.Local
