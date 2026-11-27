import SSSP.Primitives.RetainedIncidenceEdgeStep

/-! Mathematical coverage of the two executed incidence packets per edge. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

 theorem incidence_orientation_coverage {G : Multigraph} {count : ℕ} (same : count=2*G.m)
    (source target : Fin G.n) (edge : Fin G.m) (step : G.EdgeStep source target edge) :
    ∃handle : Fin count,incidenceSourceSpec same handle=source ∧
      incidenceTargetSpec same handle=target ∧ incidenceEdgeSpec same handle=edge :=by
  rcases step with ⟨hs,ht⟩|⟨hs,ht⟩
  · let handle : Fin count:=⟨2*edge.val,by rw [same];omega⟩
    have decoded : incidenceEdgeSpec same handle=edge :=by
      apply Fin.ext
      dsimp only [incidenceEdgeSpec,handle]
      omega
    have direction : incidenceForwardSpec handle.val=true :=by
      simp only [incidenceForwardSpec,handle,decide_eq_true_eq]
      omega
    refine ⟨handle,?_,?_,decoded⟩
    · simpa only [incidenceSourceSpec,direction,↓reduceIte,decoded] using hs
    · simpa only [incidenceTargetSpec,direction,↓reduceIte,decoded] using ht
  · let handle : Fin count:=⟨2*edge.val+1,by rw [same];omega⟩
    have decoded : incidenceEdgeSpec same handle=edge :=by
      apply Fin.ext
      dsimp only [incidenceEdgeSpec,handle]
      omega
    have direction : incidenceForwardSpec handle.val=false :=by
      simp only [incidenceForwardSpec,handle,decide_eq_false_iff_not]
      omega
    refine ⟨handle,?_,?_,decoded⟩
    · simpa only [incidenceSourceSpec,direction,Bool.false_eq_true,↓reduceIte,decoded] using ht
    · simpa only [incidenceTargetSpec,direction,Bool.false_eq_true,↓reduceIte,decoded] using hs
end SSSP.Primitives
