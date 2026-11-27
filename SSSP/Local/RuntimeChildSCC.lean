import SSSP.Local.RuntimeStrictThresholds
import SSSP.Local.FlattenedChildThresholds
import SSSP.Local.HierarchyRankCompleteness

/-! The actual class-flattened children are exact strict-threshold SCC classes
on their state terminals. This is the partition needed for provenance DAGs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
namespace RuntimeClassFlattening
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimeClassFlattening G T D pivots hn hp)

 theorem same_child_scc
    (c C : Fin ((output.source.source.computed.prepared.packing.arrays.inverse.size+
      output.source.source.joinPacking.pivotArrays.inverse.size)+
        (sortLocalJoinRecords output.source.gridded.source.records).val.length))
    (hc : output.flattened.rewired.forest.parent c=some C)
    (hC : 0<roundedForestHeight output.source.gridded output.source.heights_nonnegative C)
    (s t : Fin output.source.source.computed.prepared.packing.arrays.inverse.size)
    (hs : output.flattened.rewired.forest.IsAncestor c (output.source.terminal s))
    (ht : output.flattened.rewired.forest.IsAncestor c (output.source.terminal t)) :
    DirThresholdSCC G T D
      (fun w=>w<roundedForestHeight output.source.gridded output.source.heights_nonnegative C)
      (output.source.source.computed.prepared.packing.index.symm s)
      (output.source.source.computed.prepared.packing.index.symm t) := by
  have hr : ∀r∈output.source.gridded.source.records,0≤r.2.2 := by
    rw [output.source.source_eq]
    exact fun r h=>le_of_lt (output.source.source.records_positive r h)
  have hz : ∀s,output.source.gridded.source.merges.height (output.source.terminal s)=0 :=
    fun s=>output.source.gridded.source.leaf_height_zero hr _
  apply (output.source.terminal_strict_scc _ s t).mp
  exact flattened_child_raw_strict output.source.gridded hr output.source.terminal hz output.flattened c C hc hC s t hs ht

 theorem distinct_children_not_scc
    (C c1 c2 : Fin ((output.source.source.computed.prepared.packing.arrays.inverse.size+
      output.source.source.joinPacking.pivotArrays.inverse.size)+
        (sortLocalJoinRecords output.source.gridded.source.records).val.length))
    (hp1 : output.flattened.rewired.forest.parent c1=some C)
    (hp2 : output.flattened.rewired.forest.parent c2=some C) (hne : c1≠c2)
    (s t : Fin output.source.source.computed.prepared.packing.arrays.inverse.size)
    (hs : output.flattened.rewired.forest.IsAncestor c1 (output.source.terminal s))
    (ht : output.flattened.rewired.forest.IsAncestor c2 (output.source.terminal t)) :
    ¬DirThresholdSCC G T D
      (fun w=>w<roundedForestHeight output.source.gridded output.source.heights_nonnegative C)
      (output.source.source.computed.prepared.packing.index.symm s)
      (output.source.source.computed.prepared.packing.index.symm t) := by
  intro hSCC
  have hlca := lca_of_distinct_children output.flattened.rewired.forest C c1 c2 _ _ hp1 hp2 hne hs ht
  have hlo := flattened_lca_raw_lower output.source.gridded output.source.heights_nonnegative
    output.source.terminal output.flattened s t C hlca
  have hlt := (output.source.terminal_strict_scc _ s t).mpr hSCC
  exact not_lt_of_ge hlo hlt

end RuntimeClassFlattening
end SSSP.Local
