import SSSP.Primitives.RetainedMSTRelaxationReference

/-! Erased invariant bridge for the actual MST frontier. Only the existing
cut/frontier arguments are reused here; algorithm and raw traces stay separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem retainedMSTBestConsistent_of_scanInv {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (state : RetainedMSTGrowthState Q.H)
    (growth : ℕ) (visited : Fin Q.H.n→Option ℕ) (current : Fin Q.H.n)
    (done : List (Fin Q.H.m)) (invariant : ScanInv Q growth visited current done state.reference) :
    RetainedMSTBestConsistent input state :=by
  intro vertex old previous key member
  have referencePrevious : state.reference.bestEdge vertex=some old :=
    (state.bestEdge.read_reference vertex).symm.trans previous
  have referenceMember : (key,vertex)∈state.reference.heap.entries :=by
    change (key,vertex)∈state.heap.reference.view.entries
    rw [CountedFibHeap.reference_view]
    exact member
  obtain ⟨found,foundValue,keyValue⟩:=(invariant.entries_iff key vertex).mp referenceMember
  rw [referencePrevious] at foundValue
  have same : old=found:=Option.some.inj foundValue
  rwa [←same] at keyValue

 theorem relaxRetainedMSTBoundary_scan_reference {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (edge : Fin Q.H.m) (current : Fin Q.H.n)
    (growth : ℕ) (visited : Fin Q.H.n→Option ℕ)
    (outside : visited (Q.H.otherEnd current edge)≠some growth)
    (state : RetainedMSTGrowthState Q.H) :
    (relaxRetainedMSTBoundary input edge (Q.H.otherEnd current edge) state).val.reference=
      (scanIncEdges Q growth visited current [edge] state.reference).val :=by
  rw [relaxRetainedMSTBoundary_reference]
  simp only [scanIncEdges,readGrowthOtherEnd_val,Comp.bind_val',Comp.emit_val,
    readGrowthEdgeKey_val,outside,decide_false,Bool.false_eq_true,↓reduceIte,
    KnownInitializableArray.read_val,RetainedMSTGrowthState.reference]
  cases previous : state.bestEdge.reference (Q.H.otherEnd current edge) with
  | none=>rfl
  | some old=>
    simp only [Comp.bind_val',readGrowthEdgeKey_val,edgeKeyCmp]
    split_ifs <;>rfl
end SSSP.Primitives
