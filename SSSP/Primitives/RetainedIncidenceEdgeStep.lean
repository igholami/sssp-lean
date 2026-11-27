import SSSP.Primitives.RetainedIncidenceSemantics

/-! Every actual decoded incidence describes one orientation of its input
edge, including loops. Endpoint functions here are erased graph denotations. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
 theorem incidence_edgeStep {G : Multigraph} {count : ℕ} (same : count=2*G.m)
    (handle : Fin count) :
    G.EdgeStep (incidenceSourceSpec same handle) (incidenceTargetSpec same handle)
      (incidenceEdgeSpec same handle) :=by
  unfold incidenceSourceSpec incidenceTargetSpec
  by_cases forward : incidenceForwardSpec handle.val=true
  · simp only [forward,↓reduceIte]
    exact Or.inl ⟨rfl,rfl⟩
  · simp only [forward,↓reduceIte]
    exact Or.inr ⟨rfl,rfl⟩
end SSSP.Primitives
