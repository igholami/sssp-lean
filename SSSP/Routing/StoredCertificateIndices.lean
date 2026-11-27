import SSSP.Primitives.DependentTableValues

/-! Materialize final certificate identifiers from the actual best-edge,
round-assignment and dictionary-index arrays. Bounds are erased certificates. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
variable {m count names : ℕ} (best : Fin m → Fin m) (assignment : Fin m → ℕ)
  (dictionary : Fin count → ℕ)
  (valid : ∀e,∃ h : assignment (best e)<count,dictionary ⟨assignment (best e),h⟩<names)

noncomputable def readStoredCertificateIndex (e : Fin m) : Comp (Fin names) :=
  let representative := Comp.emit .arrayRead (best e)
  let position := Comp.emit .arrayRead (assignment representative.val)
  let identifier := Comp.emit .arrayRead (dictionary ⟨position.val,(valid e).choose⟩)
  { val := ⟨identifier.val,(valid e).choose_spec⟩
    trace := representative.trace++position.trace++identifier.trace }

@[simp] theorem readStoredCertificateIndex_val (e : Fin m) :
    (readStoredCertificateIndex best assignment dictionary valid e).val.val=
      dictionary ⟨assignment (best e),(valid e).choose⟩ := rfl

@[simp] theorem readStoredCertificateIndex_cost (e : Fin m) :
    (readStoredCertificateIndex best assignment dictionary valid e).cost=3 := rfl

noncomputable def buildStoredCertificateIndices : Comp (Fin m → Fin names) :=
  buildDependentTable (readStoredCertificateIndex best assignment dictionary valid)

@[simp] theorem buildStoredCertificateIndices_val (e : Fin m) :
    (buildStoredCertificateIndices best assignment dictionary valid).val e=
      (readStoredCertificateIndex best assignment dictionary valid e).val := by
  exact buildDependentTable_val _ e

 theorem buildStoredCertificateIndices_cost :
    (buildStoredCertificateIndices best assignment dictionary valid).cost=5*m := by
  rw [buildStoredCertificateIndices,buildDependentTable_cost]
  simp only [readStoredCertificateIndex_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega
end SSSP.Routing
