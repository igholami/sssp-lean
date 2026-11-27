import SSSP.Local.ClassOrderReconstruction
import SSSP.Primitives.KruskalGroupedConnectivity

/-! Full connectivity of the actual class-bucket reconstruction depends only
on the original endpoint records. All event weights are retained by the
implementation; this theorem merely erases their threshold predicates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem buildClassedJoinForest_connected {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (u v : Fin n) :
    (buildClassedJoinForest source).val.index.forest.sameComponent
      ((buildClassedJoinForest source).val.index.leaf u) ((buildClassedJoinForest source).val.index.leaf v) ↔
      ufEquiv (source.map fun event => UFOp.union event.original.1 event.original.2.1) u v := by
  let ordered := storedBucketOrder ClassifiedJoinRecord.classID source
  let records := copyRoundedClassRecords ordered.val
  let leaves := buildEnumeratedKruskalLeaves records.val
  let events := enumerateKruskalEvents records.val
  have hfloor : ∀e∈events.val,∀r,(leaves.val r).val<e.node.val := by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor records.val
  let index := buildKruskalMergeIndex leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
  have hl : index.val.leaf=leaves.val :=
    buildKruskalMergeIndex_leaf leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
  have hconn := buildKruskalMergeIndex_connected leaves.val
    (by rw [buildEnumeratedKruskalLeaves_val];exact enumeratedKruskalLeaf_injective records.val)
    events.val (enumerateKruskalEvents_order records.val) hfloor u v
  have hops : kruskalUnionOps events.val=
      ordered.val.map (fun event => UFOp.union event.original.1 event.original.2.1) := by
    have hm := congrArg (List.map (fun r : WeightedMergeRecord n => UFOp.union r.1 r.2.1))
      (enumerateKruskalEvents_records records.val)
    have h₀ : kruskalUnionOps events.val=records.val.map (fun r => UFOp.union r.1 r.2.1) := by
      simpa only [kruskalUnionOps,List.map_map,Function.comp_def] using hm
    rw [h₀,copyRoundedClassRecords_val,List.map_map]
    rfl
  have hp : (ordered.val.map (fun event => UFOp.union event.original.1 event.original.2.1)).Perm
      (source.map (fun event => UFOp.union event.original.1 event.original.2.1)) :=
    (storedBucketOrder_perm ClassifiedJoinRecord.classID source).map _
  have hedge : (fun a b => UFOp.union a b∈kruskalUnionOps events.val)=
      (fun a b => UFOp.union a b∈source.map (fun event => UFOp.union event.original.1 event.original.2.1)) := by
    funext a b
    apply propext
    rw [hops]
    exact hp.mem_iff
  change index.val.forest.sameComponent (index.val.leaf u) (index.val.leaf v) ↔ _
  rw [hl]
  apply hconn.trans
  unfold ufEquiv
  rw [hedge]

end SSSP.Local
