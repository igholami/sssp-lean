import SSSP.Outer.OuterInnerForest
import SSSP.Outer.OuterInnerStreamCost

/-! Cost composition for the implemented inner forest. Every term comes from
an executed cache, bucket, record copy, union-find or tree-query constructor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] OwnerDecomp.h outerSeparateSteps buildOuterInnerStream
  copyOuterInnerRounded storedBucketOrder buildEnumeratedKruskalLeaves enumerateKruskalEvents
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (trees : OuterBlockSelections D cert hmst)

theorem buildOuterInnerForest_cost (hn : 1 ≤ parts.size) :
    (buildOuterInnerForest (D := D) (cert := cert) (hmst := hmst) p index parts trees).cost ≤
      (buildOuterInnerStream (D := D) (cert := cert) (hmst := hmst) p index parts trees).cost+
        2*(outerSeparateSteps D+1)+
        126*(buildOuterInnerStream (D := D) (cert := cert) (hmst := hmst) p index parts trees).val.events.length+
        3*parts.size*ufB1 parts.size+47*parts.size+1+
        1100*treeQueryOverhead*(parts.size+(buildOuterInnerStream (D := D) (cert := cert) (hmst := hmst) p index parts trees).val.events.length+1) := by
  let stream := buildOuterInnerStream (D := D) (cert := cert) (hmst := hmst) p index parts trees
  let ordered := storedBucketOrder (fun e : OuterInnerEvent p index parts trees => e.classID) stream.val.events
  let records := copyOuterInnerRounded p index parts trees ordered.val
  let leaves := buildEnumeratedKruskalLeaves records.val
  let events := enumerateKruskalEvents records.val
  have hfloor : ∀e∈events.val,∀r,(leaves.val r).val<e.node.val := by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor records.val
  let forest := buildKruskalMergeIndex leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
  let classes := buildOuterInnerNodeClasses p index parts trees parts.size ordered.val
  have hol : ordered.val.length=stream.val.events.length :=
    (storedBucketOrder_perm (fun e : OuterInnerEvent p index parts trees => e.classID) stream.val.events).length_eq
  have hrl : records.val.length=stream.val.events.length := by
    rw [copyOuterInnerRounded_val,List.length_map,hol]
  have hel : events.val.length=stream.val.events.length := by
    rw [enumerateKruskalEvents_length,hrl]
  have ho := storedBucketOrder_cost (fun e : OuterInnerEvent p index parts trees => e.classID) stream.val.events
  have hr := copyOuterInnerRounded_cost p index parts trees ordered.val
  have hl := buildEnumeratedKruskalLeaves_cost records.val
  have he := enumerateKruskalEvents_cost records.val
  have hf := buildKruskalMergeIndex_cost leaves.val events.val hn
    (enumerateKruskalEvents_order records.val) hfloor
  have hc := buildOuterInnerNodeClasses_cost p index parts trees parts.size ordered.val
  change ordered.cost = _ at ho
  change records.cost = _ at hr
  change leaves.cost = _ at hl
  change events.cost = _ at he
  change forest.cost ≤ _ at hf
  change classes.cost ≤ _ at hc
  conv at hr => rhs;rw [hol]
  conv at hc => rhs;rw [hol]
  conv at he => rhs;rw [hrl]
  conv at hf => rhs;rw [hel,hrl]
  unfold buildOuterInnerForest
  simp only [Comp.cost,List.length_append]
  change stream.cost+ordered.cost+records.cost+leaves.cost+events.cost+forest.cost+classes.cost ≤
    stream.cost+2*(outerSeparateSteps D+1)+126*stream.val.events.length+
      3*parts.size*ufB1 parts.size+47*parts.size+1+
      1100*treeQueryOverhead*(parts.size+stream.val.events.length+1)
  omega

end SSSP.Outer
