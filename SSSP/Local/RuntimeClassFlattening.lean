import SSSP.Local.RuntimeLocalGridAssembly
import SSSP.Local.ForestClassFlattening

/-! Runtime local reconstruction followed by its actual grid and equal-class
suppression passes. This retains raw IDs; terminal pruning packs them later. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

namespace RuntimeLocalGridAssembly
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimeLocalGridAssembly G T D pivots hn hp)

 noncomputable def terminal (s : Fin output.source.computed.prepared.packing.arrays.inverse.size) :
    Fin ((output.source.computed.prepared.packing.arrays.inverse.size+output.source.joinPacking.pivotArrays.inverse.size)+
        (sortLocalJoinRecords output.gridded.source.records).val.length) :=
  enumeratedKruskalLeaf (sortLocalJoinRecords output.gridded.source.records).val
    (output.source.joinPacking.index (.inl (output.source.computed.prepared.packing.index.symm s)))

 theorem terminal_injective : Function.Injective output.terminal := by
  intro x y h
  apply output.source.computed.prepared.packing.index.symm.injective
  apply Sum.inl_injective
  apply output.source.joinPacking.index.injective
  have hh : (output.terminal x).val=(output.terminal y).val := congrArg (fun z=>z.val) h
  exact Fin.ext hh

 theorem terminal_is_leaf (s : Fin output.source.computed.prepared.packing.arrays.inverse.size) :
    ∀u,output.gridded.source.forest.parent u≠some (output.terminal s) :=
  output.gridded.source.leaf_noIncoming _
end RuntimeLocalGridAssembly

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (pivots : List (Fin G.n)) (hn : pivots.Nodup) (hp : ∀v,v∈pivots ↔ v∈D.A)

structure RuntimeClassFlattening where
  source : RuntimeLocalGridAssembly G T D pivots hn hp
  flattened : ClassFlattenedForest source.gridded.source.forest source.terminal source.gridded.classes

noncomputable def flattenRuntimeLocalClasses (hmst : T.IsMST)
    (tables : StoredRadialTables (localRadialParams G T D))
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    Comp (RuntimeClassFlattening G T D pivots hn hp) :=
  Comp.bind (assembleRuntimeLocalGrid G T D pivots hn hp hmst tables cuts hc) fun source=>
  Comp.bind (flattenForestClasses source.gridded.source.forest source.terminal source.gridded.classes) fun flat=>
    Comp.pure ⟨source,flat⟩

end SSSP.Local
