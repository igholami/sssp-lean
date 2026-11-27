import SSSP.Primitives.RetainedMSTGrowthState
import SSSP.Primitives.CountedEdgeKeyCompare

/-! Actual boundary-key update for a single MST incidence. The optional
best-edge tag and the key-comparison dispatch are charged. All heap/array
operations retain the raw traces of their known implementations. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

@[inline] noncomputable def relaxRetainedMSTBoundary {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (edge : Fin Q.H.m) (vertex : Fin Q.H.n)
    (state : RetainedMSTGrowthState Q.H) : Comp (RetainedMSTGrowthState Q.H) :=
  (state.bestEdge.read vertex).bind fun previous=>
  (input.readKey edge).bind fun key=>
  (Comp.emit .wordCmp previous.isSome).bindCertified fun tested sameTest=>
  (Comp.branchValue tested).bindCertified fun selected sameSelected=>
    if present : selected=true then
      have hasPrevious : previous.isSome=true :=by
        have same : selected=previous.isSome :=sameSelected.trans sameTest
        exact same.symm.trans present
      (input.readKey (previous.get hasPrevious)).bind fun oldKey=>
      (countedEdgeKeyLe oldKey key).bind fun oldLe=>
      (Comp.branchValue oldLe).bind fun keep=>
        if keep then Comp.pure state else
          (state.heap.decreaseKey vertex key).bind fun heap=>
          (state.bestEdge.write vertex (some edge)).bind fun best=>
            Comp.pure ⟨heap,best⟩
    else
      (state.heap.insert key vertex).bind fun heap=>
      (state.bestEdge.write vertex (some edge)).bind fun best=>
        Comp.pure ⟨heap,best⟩

/-- Value equation used by the erased heap/frontier invariant. -/
theorem relaxRetainedMSTBoundary_val {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (edge : Fin Q.H.m) (vertex : Fin Q.H.n)
    (state : RetainedMSTGrowthState Q.H) :
    (relaxRetainedMSTBoundary input edge vertex state).val=
      match (state.bestEdge.read vertex).val with
      | none=>⟨(state.heap.insert (Q.edgeKey edge) vertex).val,
          (state.bestEdge.write vertex (some edge)).val⟩
      | some old=>if (countedEdgeKeyLe (Q.edgeKey old) (Q.edgeKey edge)).val then state else
          ⟨(state.heap.decreaseKey vertex (Q.edgeKey edge)).val,
            (state.bestEdge.write vertex (some edge)).val⟩ :=by
  cases previous : (state.bestEdge.read vertex).val <;>
    simp [relaxRetainedMSTBoundary,Comp.bindCertified,previous]
  split_ifs <;>rfl

/-- Erased consistency condition; the heap key agrees with the best-edge
cell actually returned by the known array operation. -/
def RetainedMSTBestConsistent {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (_input : RetainedMSTQuotient Q live) (state : RetainedMSTGrowthState Q.H) : Prop :=
  ∀vertex old,(state.bestEdge.read vertex).val=some old→
    ∀key,(key,vertex)∈state.heap.logicalView.entries→key=Q.edgeKey old
end SSSP.Primitives
