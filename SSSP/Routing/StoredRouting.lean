import SSSP.Routing.StoredRoutingCost
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
/-- Run routing on the retained graph; transport the certified result type only.
Dictionary entries, certificate indices and computation traces remain those
returned by the actual retained-input routing computation. -/
noncomputable def nameStoredRoutes (G H : PivotGraph) (h : H=G) : LVComp (RouteCertificate G) :=
  let run := nameConstructedRoutes H
  h ▸ run

theorem nameStoredRoutes_expectedCost (G H : PivotGraph) (h : H=G) :
    LVComp.expectedCost (nameStoredRoutes G H h)=LVComp.expectedCost (nameConstructedRoutes H) := by
  subst H
  rfl
theorem nameStoredRoutes_spec (G H : PivotGraph) (h : H=G) :
    let p := nameStoredRoutes G H h
    LVComp.AlwaysCorrect p (fun cert =>
      cert.P = certP G ∧
      cert.dict.length ≤ 3500 * G.t * (uParam G.t)^2 ∧
      cert.P ≤ 16 * 256 * (4 * (uParam G.t : ℝ)+3)*(uParam G.t : ℝ)^2) ∧
    LVComp.expectedCost p ≤
      (100000000 * (treeQueryOverhead : ENNReal))*
        ((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4+1) := by
  subst H
  exact ⟨nameConstructedRoutes_correct G,nameConstructedRoutes_expectedCost_le G⟩
end SSSP.Routing
