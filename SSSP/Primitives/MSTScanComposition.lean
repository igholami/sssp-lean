import SSSP.Primitives.MST

/-! Erased sequencing equation for the established reference traversal. This
lets the physical pointer loop reuse its existing complete cut invariant. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem scanIncEdges_cons_val {G : Multigraph} (Q : QuotientGraph G) (growth : ℕ)
    (visited : Fin Q.H.n→Option ℕ) (current : Fin Q.H.n) (edge : Fin Q.H.m)
    (remaining : List (Fin Q.H.m)) (state : GrowthState Q.H) :
    (scanIncEdges Q growth visited current (edge::remaining) state).val=
      (scanIncEdges Q growth visited current remaining
        (scanIncEdges Q growth visited current [edge] state).val).val :=by
  rw [scanIncEdges,scanIncEdges]
  simp only [Comp.bind_val',readGrowthOtherEnd_val,readGrowthEdgeKey_val,Comp.emit_val,
    KnownInitializableArray.read_val]
  by_cases inside : visited (Q.H.otherEnd current edge)=some growth
  · simp only [inside,decide_true,↓reduceIte]
    rfl
  · simp only [inside,decide_false,Bool.false_eq_true,↓reduceIte,Comp.bind_val',
      KnownInitializableArray.read_val,readGrowthEdgeKey_val]
    cases previous : state.bestEdge (Q.H.otherEnd current edge) with
    | none=>rfl
    | some old=>
      simp only [Comp.bind_val',readGrowthEdgeKey_val]
      split_ifs <;>rfl
end SSSP.Primitives
