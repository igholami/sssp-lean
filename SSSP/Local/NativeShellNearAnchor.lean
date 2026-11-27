import SSSP.Local.StateGraph

/-! Anchors are constant on the supplied near-edge reachability classes. -/
set_option autoImplicit false
namespace SSSP.Local.RadialParams
open SSSP.Model SSSP.Primitives
variable {G : SSSP.Local.PosGraph} (P : SSSP.Local.RadialParams G)

theorem compAnchor_eq_of_nearReach {x y : Fin G.n}
    (h : ReachableIn G.toMultigraph P.nearEdgeSet x y) : P.compAnchor x=P.compAnchor y := by
  obtain ⟨walk,hedges⟩ := h
  induction walk with
  | nil => rfl
  | cons e he rest ih =>
    have hn : P.isNearRadial e=true := (Finset.mem_filter.mp hedges.1).2
    exact (P.compAnchor_eq_of_nearEdge hn he).trans (ih hedges.2)

end SSSP.Local.RadialParams
