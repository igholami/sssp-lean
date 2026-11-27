import SSSP.Local.RuntimeTinyMiddleConnectivity
import SSSP.Local.RuntimeMiddleGridPresence

/-! Complete actual local inner construction: shared tiny representatives,
per-component sorted tiny forest, integer-class middle forest, implemented
graft, and materialized global-terminal map. Production inputs are built from
the retained owner/radial/threshold/name pipeline; no numeric table is supplied. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] runtimeSeparateSteps buildRuntimeTinyRepresentatives
  buildRuntimeTinyJoinForest buildRuntimeMiddleJoinForest buildRuntimeTinyMiddleExpansion
  buildRuntimeGlobalTerminalMap buildStoredLocalTypeIPrelude
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

structure RuntimeLocalInnerData (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) (hlarge : 2*(L G.n)^4<G.n) where
  representative : RuntimeTinyRepresentativeArray p prelude
  tiny : RuntimeTinyJoinForest p prelude
  middle : RuntimeMiddleJoinForest p prelude hlarge representative
  joined : RuntimeTinyMiddleExpansion tiny middle
  global : RuntimeGlobalTerminalArray p prelude representative
  presence : RuntimeMiddleGridPresence prelude

noncomputable def buildRuntimeLocalInnerData (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) (hlarge : 2*(L G.n)^4<G.n)
    (presence : RuntimeMiddleGridPresence prelude) : Comp (RuntimeLocalInnerData p prelude hlarge) :=
  Comp.bind (buildRuntimeTinyRepresentatives prelude) fun representative =>
  Comp.bind (buildRuntimeTinyJoinForest p prelude) fun tiny =>
  Comp.bind (buildRuntimeMiddleJoinForest p prelude hlarge representative) fun middle =>
  Comp.bind (buildRuntimeTinyMiddleExpansion tiny middle) fun joined =>
  Comp.bind (buildRuntimeGlobalTerminalMap p prelude representative) fun global =>
    Comp.pure ⟨representative,tiny,middle,joined,global,presence⟩

 theorem buildRuntimeLocalInnerData_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (presence : RuntimeMiddleGridPresence prelude) :
    (buildRuntimeLocalInnerData p prelude hlarge presence).cost≤12*computed.prepared.partition.size+
      (1966+6*Nat.clog 2 (localB G.n+2)+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1))*
        computed.prepared.packing.arrays.inverse.size+
      6*computed.prepared.packing.arrays.inverse.size*ufB1 computed.prepared.packing.arrays.inverse.size+
      2*runtimeSeparateSteps G T data+8 := by
  let representative := buildRuntimeTinyRepresentatives prelude
  let tiny := buildRuntimeTinyJoinForest p prelude
  let middle := buildRuntimeMiddleJoinForest p prelude hlarge representative.val
  let joined := buildRuntimeTinyMiddleExpansion tiny.val middle.val
  let global := buildRuntimeGlobalTerminalMap p prelude representative.val
  have hn : 1≤computed.prepared.packing.arrays.inverse.size := by
    have hh := (computed.prepared.packing.index ((localRadialParams G T data.decomp).inNativeState
      ⟨0,(reducedGraph G T).n_pos⟩)).isLt
    omega
  have hr := buildRuntimeTinyRepresentatives_cost prelude
  have ht := buildRuntimeTinyJoinForest_cost p hmst prelude hn
  have hm := buildRuntimeMiddleJoinForest_cost p prelude hlarge representative.val
  have hj := buildRuntimeTinyMiddleExpansion_cost tiny.val middle.val
  have hg := buildRuntimeGlobalTerminalMap_cost p prelude representative.val
  change representative.cost=_ at hr
  change tiny.cost≤_ at ht
  change middle.cost≤_ at hm
  change joined.cost≤_ at hj
  change global.cost≤_ at hg
  simp only [buildRuntimeLocalInnerData,Comp.bind_cost',Comp.pure_cost]
  change representative.cost+(tiny.cost+(middle.cost+(joined.cost+(global.cost+0))))≤_
  nlinarith

namespace RuntimeLocalInnerData
variable {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} (inner : RuntimeLocalInnerData p prelude hlarge)

 theorem root_iff (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    inner.joined.expansion.result.forest.rootOf (inner.joined.expansion.result.terminalLeaf u)=
      inner.joined.expansion.result.forest.rootOf (inner.joined.expansion.result.terminalLeaf v) ↔
        inner.global.val u=inner.global.val v := by
  rw [inner.global.property u,inner.global.property v]
  exact inner.joined.root_iff inner.presence u v

 theorem terminal_injective : Function.Injective inner.joined.expansion.result.terminalLeaf :=
  RuntimeTinyMiddleExpansion.terminal_injective inner.tiny inner.middle inner.joined

 theorem terminal_leaf (s : Fin computed.prepared.packing.arrays.inverse.size) :
    ∀u,inner.joined.expansion.result.forest.parent u≠some (inner.joined.expansion.result.terminalLeaf s) :=
  RuntimeTinyMiddleExpansion.terminal_leaf inner.tiny inner.middle inner.joined s

 theorem terminal_descendant (u : Fin inner.joined.expansion.result.size) :
    ∃v,inner.joined.expansion.result.forest.IsAncestor u (inner.joined.expansion.result.terminalLeaf v) :=
  RuntimeTinyMiddleExpansion.terminal_descendant inner.tiny inner.middle inner.joined u

 theorem size_le : inner.joined.expansion.result.size≤2*computed.prepared.packing.arrays.inverse.size :=
  RuntimeTinyMiddleExpansion.size_le inner.tiny inner.middle inner.joined

end RuntimeLocalInnerData

structure RuntimeLocalInnerPipeline (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hlarge : 2*(L G.n)^4<G.n) where
  source : StoredLocalTypeIPrelude G T
  inner : RuntimeLocalInnerData source.source.supportData source.localData hlarge

noncomputable def buildRuntimeLocalInnerPipeline (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) : Comp (RuntimeLocalInnerPipeline G T hlarge) :=
  let source := buildStoredLocalTypeIPrelude G T hmst hlarge
  let inner := buildRuntimeLocalInnerData source.val.source.supportData source.val.localData hlarge
    (buildStoredLocalTypeIPrelude_gridPresence G T hmst hlarge)
  {val:=⟨source.val,inner.val⟩,trace:=source.trace++inner.trace}

 theorem buildRuntimeLocalInnerPipeline_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    (buildRuntimeLocalInnerPipeline G T hmst hlarge).cost=
      (buildStoredLocalTypeIPrelude G T hmst hlarge).cost+
        (buildRuntimeLocalInnerData (buildStoredLocalTypeIPrelude G T hmst hlarge).val.source.supportData
          (buildStoredLocalTypeIPrelude G T hmst hlarge).val.localData hlarge
          (buildStoredLocalTypeIPrelude_gridPresence G T hmst hlarge)).cost := by
  simp only [buildRuntimeLocalInnerPipeline,Comp.cost,List.length_append]

end SSSP.Local
