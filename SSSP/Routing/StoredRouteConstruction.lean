import SSSP.Routing.StoredCertificateLoop
import SSSP.Routing.StoredRoutePostprocessing

/-! Routing construction retaining deduplicated edges, accepted-round arrays,
and the final computed dictionary/index cache. Validity is proof-only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

structure StoredRoutingDedup (G : PivotGraph) where
  result : List (Fin G.M)×(Fin G.M→Fin G.M)
  result_eq : result=(dedupPivotEdges G).val

noncomputable def buildStoredRoutingDedup (G : PivotGraph) : Comp (StoredRoutingDedup G) :=
  let run := dedupPivotEdges G
  ⟨⟨run.val,rfl⟩,run.trace⟩

 theorem StoredRoutingDedup.simple {G : PivotGraph} (out : StoredRoutingDedup G) :
    SimpleEdgeList G out.result.1 := by rw [out.result_eq];exact (dedupPivotEdges_spec G).1

 def RoutingLoopProperty (G : PivotGraph) (edges : List (Fin G.M))
    (result : (Fin G.M→ℕ)×List ℝ) : Prop :=
  result.2.length≤(Nat.log 2 edges.length+1)*1120*G.t*uParam G.t+32*G.t ∧
    ∀e∈edges,∃h : result.1 e<result.2.length,
      let value := result.2[result.1 e]'h
      value∈Set.range G.a ∧ value≤G.a e ∧∃walk : G.Walk (G.u e) (G.v e),walk.len≤certP G*value

 theorem StoredRoutingDedup.loopCorrect {G : PivotGraph} (out : StoredRoutingDedup G) :
    LVComp.AlwaysCorrect (runStoredCertificateLoop G out.result.1.length out.result.1 out.simple)
      (RoutingLoopProperty G out.result.1) := by
  exact (runStoredCertificateLoop_spec G out.result.1.length out.result.1 out.simple (le_refl _)).1

 theorem StoredRoutingDedup.finalValidity {G : PivotGraph} (out : StoredRoutingDedup G)
    (result : (Fin G.M→ℕ)×List ℝ) (correct : RoutingLoopProperty G out.result.1 result) :
    FinalRouteValidity G out.result.2 result := by
  rw [out.result_eq]
  apply finalRoutingAssignment_spec G result
  intro e member
  apply correct.2 e
  rw [out.result_eq]
  exact member

noncomputable def nameConstructedRoutes (G : PivotGraph) : LVComp (RouteCertificate G) :=
  if empty : G.M=0 then
    LVComp.ofComp (buildStoredEmptyRouteCertificate G empty)
  else
    LVComp.seq (LVComp.ofComp (buildStoredRoutingDedup G)) fun frame =>
      LVComp.seqWith (runStoredCertificateLoop G frame.result.1.length frame.result.1 frame.simple)
        fun outcome supported =>
          LVComp.ofComp (buildStoredRoutePostprocessing G frame.result.2 outcome.val
            (frame.finalValidity outcome.val (frame.loopCorrect outcome supported)))
end SSSP.Routing
