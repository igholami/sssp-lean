import SSSP.Local.RuntimeLocalForestCost
import SSSP.Local.RuntimeNativeEntryConstruction
import SSSP.Local.RuntimeOriginalGeodesic
import SSSP.Local.RuntimeStateGraphSize

/-! The public local result shares the actual forest's packed state arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical

structure RuntimeLocalResultInput (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hlarge : 2*(L G.n)^4<G.n) where
  source : RuntimeLocalForestPipeline G T hlarge
  graph : ConstructedRuntimeStateGraph
    (localRadialParams G T source.source.source.source.radial.owners.decomp)
    source.source.source.source.computed.prepared
  nativeEntry : Fin G.n→Fin graph.graph.N
  nativeEntry_eq : ∀v,nativeEntry v=graph.stateIndex
    ((localRadialParams G T source.source.source.source.radial.owners.decomp).inNativeState v)
  graphStateIndex_eq : ∀s,graph.stateIndex.symm s=
    source.source.source.source.computed.prepared.packing.index.symm (Fin.cast graph.n_eq s)

theorem buildRuntimeLocalForestPipeline_arcs_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    (buildRuntimeLocalForestPipeline G T hmst hlarge).val.source.source.source.computed.prepared.arcs.length≤
      8*(reducedGraph G T).m+2*G.n := by
  let radial := buildStoredLocalRadialCache G T
  let P := localRadialParams G T radial.val.owners.decomp
  have h := enumerateStoredStateArcs_length_tight P radial.val.cache.tables
  change (enumerateStoredStateArcs P radial.val.cache.tables).val.val.length≤
    8*(reducedGraph G T).m+2*G.n
  exact h

noncomputable def buildRuntimeLocalResultInput (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) : Comp (RuntimeLocalResultInput G T hlarge) :=
  let source := buildRuntimeLocalForestPipeline G T hmst hlarge
  let P := localRadialParams G T source.val.source.source.source.radial.owners.decomp
  let graph := buildRuntimeStateGraph P source.val.source.source.source.computed.prepared
  let entry := buildRuntimeNativeEntries P source.val.source.source.source.computed.prepared.packing
  { val := ⟨source.val,graph.val,entry.val.val,entry.val.property,fun _ =>rfl⟩
    trace := source.trace++graph.trace++entry.trace }

attribute [local irreducible] buildRuntimeLocalForestPipeline buildRuntimeStateGraph buildRuntimeNativeEntries

theorem buildRuntimeLocalResultInput_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    (buildRuntimeLocalResultInput G T hmst hlarge).cost≤
      (buildRuntimeLocalForestPipeline G T hmst hlarge).cost+152*(reducedGraph G T).m+47*G.n := by
  let source := buildRuntimeLocalForestPipeline G T hmst hlarge
  let P := localRadialParams G T source.val.source.source.source.radial.owners.decomp
  let input := source.val.source.source.source.computed.prepared
  have hg := buildRuntimeStateGraph_cost P input
  have hn : input.packing.arrays.inverse.size≤4*G.n := input.packed_size_le
  have he := buildRuntimeLocalForestPipeline_arcs_le G T hmst hlarge
  change input.arcs.length≤8*(reducedGraph G T).m+2*G.n at he
  have hentry := buildRuntimeNativeEntries_cost P input.packing
  change (buildRuntimeNativeEntries P input.packing).cost=5*G.n at hentry
  have hc : (buildRuntimeLocalResultInput G T hmst hlarge).cost=
      source.cost+(buildRuntimeStateGraph P input).cost+(buildRuntimeNativeEntries P input.packing).cost := by
    simp only [buildRuntimeLocalResultInput,Comp.cost,List.length_append]
    rfl
  rw [hc]
  dsimp only [source] at hg hn he hentry ⊢
  omega

theorem buildRuntimeLocalResultInput_arcs_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    (buildRuntimeLocalResultInput G T hmst hlarge).val.graph.graph.M≤8*(reducedGraph G T).m+2*G.n := by
  rw [(buildRuntimeLocalResultInput G T hmst hlarge).val.graph.m_eq]
  exact buildRuntimeLocalForestPipeline_arcs_le G T hmst hlarge
end SSSP.Local
