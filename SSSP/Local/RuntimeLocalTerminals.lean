import SSSP.Local.RuntimeLocalReconstruction
import SSSP.Primitives.KruskalMergeLeaves

/-! Leaf certificates for the actual state-terminal identifiers passed to
terminal-forest pruning. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

 theorem RecordedJoinForest.leaf_noIncoming {n : ℕ} (output : RecordedJoinForest n) (r : Fin n) :
    ∀u,output.forest.parent u≠some (enumeratedKruskalLeaf (sortLocalJoinRecords output.records).val r) := by
  intro u
  rw [output.parent_eq,output.merges_eq]
  change (buildKruskalMerges (buildEnumeratedKruskalLeaves (sortLocalJoinRecords output.records).val).val
    (enumerateKruskalEvents (sortLocalJoinRecords output.records).val).val).val.parent u≠_
  rw [buildEnumeratedKruskalLeaves_val]
  exact buildKruskalMerges_leaf_noIncoming _ _ (enumerateKruskalEvents_leaf_floor _) r u

 theorem RecordedJoinForest.parent_increasing {n : ℕ} (output : RecordedJoinForest n) :
    ∀u p,output.forest.parent u=some p → u.val<p.val := by
  intro u p h
  rw [output.parent_eq,output.merges_eq] at h
  exact buildLocalJoinKruskal_parents output.records u p h

namespace RuntimeLocalReconstruction
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimeLocalReconstruction G T D pivots hn hp)

 theorem terminal_is_leaf (s : Fin output.computed.prepared.packing.arrays.inverse.size) :
    ∀u,output.result.forest.parent u≠some (output.terminal s) :=
  output.result.leaf_noIncoming _

end RuntimeLocalReconstruction
end SSSP.Local
