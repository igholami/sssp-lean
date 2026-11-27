import SSSP.Primitives.RetainedIncidenceSemantics

/-! Erased incidence/owner encoding facts, used to reuse the paper's MST
invariants with actual linked incidence and owner columns. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

/-- Mathematical observation only; execution compares the actual owner code. -/
def decodeMSTOwner (code : ℕ) : Option ℕ :=if code=0 then none else some (code-1)

@[simp] theorem decodeMSTOwner_eq (code growth : ℕ) :
    decodeMSTOwner code=some growth ↔code=growth+1 :=by
  by_cases zero : code=0
  · simp [decodeMSTOwner,zero]
  · simp only [decodeMSTOwner,zero,↓reduceIte,Option.some.injEq]
    omega

/-- Proof-only owner map of the current physical column. -/
def mstOwnerView {capacity n : ℕ} (visited : RetainedScalarArray capacity ℕ n) : Fin n→Option ℕ :=
  fun vertex=>decodeMSTOwner (visited.cells[vertex.val]'(by rw [visited.size_eq];exact vertex.isLt))

theorem incidence_source_incident {H : Multigraph} {count : ℕ} (same : count=2*H.m)
    (handle : Fin count) (vertex : Fin H.n) (source : incidenceSourceSpec same handle=vertex) :
    H.u (incidenceEdgeSpec same handle)=vertex ∨H.v (incidenceEdgeSpec same handle)=vertex :=by
  unfold incidenceSourceSpec at source
  split_ifs at source
  · exact Or.inl source
  · exact Or.inr source

theorem incidence_target_otherEnd {H : Multigraph} {count : ℕ} (same : count=2*H.m)
    (handle : Fin count) (vertex : Fin H.n) (source : incidenceSourceSpec same handle=vertex) :
    incidenceTargetSpec same handle=H.otherEnd vertex (incidenceEdgeSpec same handle) :=by
  unfold incidenceSourceSpec at source
  unfold incidenceTargetSpec Multigraph.otherEnd
  by_cases forward : incidenceForwardSpec handle.val=true
  · simp only [forward,Bool.false_eq_true,↓reduceIte] at source ⊢
    rw [if_pos source]
  · simp only [forward,Bool.false_eq_true,↓reduceIte] at source ⊢
    by_cases sameSource : H.u (incidenceEdgeSpec same handle)=vertex
    · rw [if_pos sameSource,source,sameSource]
    · rw [if_neg sameSource]
end SSSP.Primitives
