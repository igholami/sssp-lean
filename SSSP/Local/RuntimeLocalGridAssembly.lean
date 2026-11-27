import SSSP.Local.RuntimeLocalTerminals
import SSSP.Local.RecordedForestGrid

/-! Actual returned forest, positive-height support grid, and classification
array. Pruning/rank provenance is a separate step toward OrderedHierarchy. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (pivots : List (Fin G.n)) (hn : pivots.Nodup) (hp : ∀v,v∈pivots ↔ v∈D.A)

structure RuntimeLocalGridAssembly where
  source : RuntimeLocalReconstruction G T D pivots hn hp
  gridded : GriddedJoinForest
    (source.computed.prepared.packing.arrays.inverse.size+source.joinPacking.pivotArrays.inverse.size)
  source_eq : gridded.source=source.result

noncomputable def assembleRuntimeLocalGrid (hmst : T.IsMST)
    (tables : StoredRadialTables (localRadialParams G T D))
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    Comp (RuntimeLocalGridAssembly G T D pivots hn hp) :=
  Comp.bind (reconstructRuntimeLocal G T D pivots hn hp hmst tables cuts hc) fun source =>
    let grid := gridRecordedJoinForest (Comp.pure source.result)
    ⟨{source:=source,gridded:=grid.val,source_eq:=rfl},grid.trace⟩

namespace RuntimeLocalGridAssembly
variable {G T D pivots hn hp} (output : RuntimeLocalGridAssembly G T D pivots hn hp)

 theorem scc (W : ℝ) (hW : 0≤W) (x y : RadialParams.StateVertex (localRadialParams G T D)) :
    forestBottleneckValue output.gridded.source.forest output.gridded.source.merges.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords output.gridded.source.records).val)
      (output.source.joinPacking.index (.inl x)) (output.source.joinPacking.index (.inl y))≤(W:WithTop ℝ) ↔
      DirThresholdSCC G T D (fun w=>w≤W) x y := by
  rw [output.source_eq]
  exact output.source.scc W hW x y

end RuntimeLocalGridAssembly
end SSSP.Local
