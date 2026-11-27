import SSSP.Primitives.RetainedMSTRelaxation

/-! Reuse of existing MST mathematics: the actual frontier update has the
same values as the established normalized reference update. No reference
trace is used by the executed algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem relaxRetainedMSTBoundary_reference {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (edge : Fin Q.H.m) (vertex : Fin Q.H.n)
    (state : RetainedMSTGrowthState Q.H) :
    (relaxRetainedMSTBoundary input edge vertex state).val.reference=
      match state.bestEdge.reference vertex with
      | none=>⟨(state.heap.reference.insert (Q.edgeKey edge) vertex).val,
          (state.bestEdge.reference.write vertex (some edge)).val⟩
      | some old=>if (edgeKeyLeM (Q.edgeKey old) (Q.edgeKey edge)).val then state.reference else
          ⟨(state.heap.reference.decreaseKey vertex (Q.edgeKey edge)).val,
            (state.bestEdge.reference.write vertex (some edge)).val⟩ :=by
  have lookup : state.bestEdge.reference vertex=(state.bestEdge.read vertex).val :=
    (state.bestEdge.read_reference vertex).symm
  rw [lookup,relaxRetainedMSTBoundary_val]
  cases previous : (state.bestEdge.read vertex).val with
  | none=>
    simp only [RetainedMSTGrowthState.reference,CountedFibHeap.insert_reference,
      CountedInitializableArray.write_reference]
  | some old=>
    dsimp only
    rw [countedEdgeKeyLe_reference]
    split_ifs <;>
      simp only [RetainedMSTGrowthState.reference,CountedFibHeap.decreaseKey_reference,
        CountedInitializableArray.write_reference]
end SSSP.Primitives
