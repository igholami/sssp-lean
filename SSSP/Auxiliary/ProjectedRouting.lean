import SSSP.Auxiliary.ProjectedGraphConstruction
import SSSP.Routing.StoredRouting
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ} (D : OwnerDecomp G T b)

/-- Construct the projected routing instance from physical arrays, then run
routing on its retained fields and actual array-size headers. -/
noncomputable def nameOwnerRoutes (flags : Fin G.n→Bool)
    (hf : ∀v,flags v=true ↔ v∈D.A) : LVComp (RouteCertificate (projectedPivotGraph D)) :=
  LVComp.seq (LVComp.ofComp (constructProjectedGraph D flags hf)) fun built =>
    nameStoredRoutes (projectedPivotGraph D) built.edges.retainedGraph built.edges.retainedGraph_eq

theorem nameOwnerRoutes_spec (flags : Fin G.n→Bool)
    (hf : ∀v,flags v=true ↔ v∈D.A) :
    LVComp.AlwaysCorrect (nameOwnerRoutes D flags hf) (fun cert =>
      cert.P=certP (projectedPivotGraph D) ∧
      cert.dict.length≤3500*D.A.card*(uParam D.A.card)^2 ∧
      cert.P≤16*256*(4*(uParam D.A.card:ℝ)+3)*(uParam D.A.card:ℝ)^2) := by
  exact LVComp.seq_alwaysCorrect
    (LVComp.ofComp (constructProjectedGraph D flags hf))
    (fun built => nameStoredRoutes (projectedPivotGraph D) built.edges.retainedGraph built.edges.retainedGraph_eq)
    (fun _=>True) _ (LVComp.ofComp_alwaysCorrect _ _ trivial)
    (fun built _ => (nameStoredRoutes_spec _ _ built.edges.retainedGraph_eq).1)

theorem nameOwnerRoutes_expectedCost (flags : Fin G.n→Bool)
    (hf : ∀v,flags v=true ↔ v∈D.A) :
    LVComp.expectedCost (nameOwnerRoutes D flags hf) ≤
      (9*G.n+6*G.m+17*(projectedPivotGraph D).M+2:ℕ)+
      (100000000*(treeQueryOverhead:ENNReal))*
        (((projectedPivotGraph D).M:ENNReal)+(D.A.card:ENNReal)*(uParam D.A.card:ENNReal)^4) := by
  unfold nameOwnerRoutes
  apply LVComp.seq_expectedCost_le _ _ (fun _=>True) _ _
    (LVComp.ofComp_alwaysCorrect _ _ trivial)
  · rw [LVComp.ofComp_expectedCost]
    exact_mod_cast constructProjectedGraph_cost D flags hf
  · intro built hb
    rw [nameStoredRoutes_expectedCost]
    have positive : 1≤(projectedPivotGraph D).t :=Finset.card_pos.mpr D.A_nonempty
    rw [built.edges.retainedGraph_eq]
    exact nameConstructedRoutes_expectedCost_nonempty (projectedPivotGraph D) positive
end SSSP.Auxiliary
