import SSSP.Routing.RetainedRoutingUFSpans

/-! Current scalar metadata of a routing merge forest. The selected edge stream
is a fixed word column plus its cached initialized-prefix length. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingMergeColumns (capacity r : ℕ) (live : List (ScalarSpan capacity)) where
  uf : RoutingUFColumns capacity r live
  componentNode : RetainedScalarArray capacity (Fin (2*r)) r
  parentCode : RetainedScalarArray capacity ℕ (2*r)
  mergeWeight : RetainedScalarArray capacity ℝ (2*r)
  mergeBand : RetainedScalarArray capacity ℕ (2*r)
  selectedRow : RetainedScalarArray capacity ℕ r
  componentOwned : ScalarArrayOwnership live componentNode
  parentOwned : ScalarArrayOwnership live parentCode
  weightOwned : ScalarArrayOwnership live mergeWeight
  bandOwned : ScalarArrayOwnership live mergeBand
  selectedOwned : ScalarArrayOwnership live selectedRow
  separate : ([selectedRow.span,mergeBand.span,mergeWeight.span,parentCode.span,componentNode.span]++uf.spans).Pairwise ScalarSpan.Disjoint
  nodeCapacity : ℕ
  nodeCapacity_eq : nodeCapacity=2*r
  nodeBase : ℕ
  nodeBase_eq : nodeBase=r
  selectedCount : ℕ

namespace RoutingMergeColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

/-- Fixed descriptor aliases; the body allocates no array and performs no
lookup. Its equality argument is erased preservation evidence. -/
@[inline] def withUF (state : RoutingMergeColumns capacity r live)
    (current : RoutingUFColumns capacity r live) (same : current.spans=state.uf.spans) : RoutingMergeColumns capacity r live where
  uf:=current
  componentNode:=state.componentNode
  parentCode:=state.parentCode
  mergeWeight:=state.mergeWeight
  mergeBand:=state.mergeBand
  selectedRow:=state.selectedRow
  componentOwned:=state.componentOwned
  parentOwned:=state.parentOwned
  weightOwned:=state.weightOwned
  bandOwned:=state.bandOwned
  selectedOwned:=state.selectedOwned
  separate:=by rw [same];exact state.separate
  nodeCapacity:=state.nodeCapacity
  nodeCapacity_eq:=state.nodeCapacity_eq
  nodeBase:=state.nodeBase
  nodeBase_eq:=state.nodeBase_eq
  selectedCount:=state.selectedCount

/-- One actual merge-event update. Both branches consume returned Boolean
registers. The capacity check gives a total implementation even for malformed
input columns; the valid-state refinement proves its failure branch unused. -/
noncomputable def step {count : ℕ} (state : RoutingMergeColumns capacity r live)
    (source target : Fin r) (weight : ℝ) (band : ℕ) (row : Fin count) :
    Comp (RoutingMergeColumns capacity r live) :=by
  let united:=Comp.invoke fun _=>state.uf.unite source target
  let base:=state.withUF united.val.current (RoutingUFColumns.unite_spans _ _ _)
  let mergedBranch:=Comp.emit .branch united.val.merged
  let run : Comp (RoutingMergeColumns capacity r live) :=if mergedBranch.val then by
    let fits:=Comp.wordLt state.selectedCount state.nodeBase
    let capacityBranch:=Comp.emit .branch fits.val
    let updated : Comp (RoutingMergeColumns capacity r live) :=if hcapacity : capacityBranch.val then by
      have countBound : state.selectedCount<r :=by
        have loadedBound : state.selectedCount<state.nodeBase :=by
          simpa only [capacityBranch,fits,Comp.emit_val,Comp.wordLt_val,decide_eq_true_eq] using hcapacity
        simpa only [state.nodeBase_eq] using loadedBound
      let nodeWord:=Comp.emit .wordAdd (state.nodeBase+state.selectedCount)
      let node : Fin (2*r):=⟨nodeWord.val,by
        change state.nodeBase+state.selectedCount<2*r
        rw [state.nodeBase_eq];omega⟩
      let winner:=readRetainedScalar state.componentNode state.componentOwned united.val.winner
      let loser:=readRetainedScalar state.componentNode state.componentOwned united.val.loser
      let parent:=Comp.emit .wordAdd (nodeWord.val+1)
      let parents1:=writeRetainedScalar state.parentCode state.parentOwned winner.val parent.val
      let parents:=writeRetainedScalar parents1.val (writeRetainedScalar_owned _ _ _ _) loser.val parent.val
      let roots:=writeRetainedScalar state.componentNode state.componentOwned united.val.winner node
      let weights:=writeRetainedScalar state.mergeWeight state.weightOwned node weight
      let bands:=writeRetainedScalar state.mergeBand state.bandOwned node band
      let selected:=writeRetainedScalar state.selectedRow state.selectedOwned ⟨state.selectedCount,countBound⟩ row.val
      let next:=Comp.emit .wordAdd (state.selectedCount+1)
      let current : RoutingMergeColumns capacity r live :={
        uf:=united.val.current
        componentNode:=roots.val
        parentCode:=parents.val
        mergeWeight:=weights.val
        mergeBand:=bands.val
        selectedRow:=selected.val
        componentOwned:=writeRetainedScalar_owned _ _ _ _
        parentOwned:=writeRetainedScalar_owned _ _ _ _
        weightOwned:=writeRetainedScalar_owned _ _ _ _
        bandOwned:=writeRetainedScalar_owned _ _ _ _
        selectedOwned:=writeRetainedScalar_owned _ _ _ _
        separate:=by
          simp only [roots,parents,parents1,weights,bands,selected,writeRetainedScalar_span,united,Comp.invoke_val]
          rw [RoutingUFColumns.unite_spans]
          exact state.separate
        nodeCapacity:=state.nodeCapacity
        nodeCapacity_eq:=state.nodeCapacity_eq
        nodeBase:=state.nodeBase
        nodeBase_eq:=state.nodeBase_eq
        selectedCount:=next.val }
      exact ⟨current,nodeWord.trace++winner.trace++loser.trace++parent.trace++parents1.trace++parents.trace++
        roots.trace++weights.trace++bands.trace++selected.trace++next.trace⟩
    else Comp.pure base
    exact ⟨updated.val,fits.trace++capacityBranch.trace++updated.trace⟩
  else Comp.pure base
  exact ⟨run.val,united.trace++mergedBranch.trace++run.trace⟩

end RoutingMergeColumns
end SSSP.Routing
