import SSSP.Routing.RouteCertificates
import SSSP.Routing.StoredCertificateIndices
import SSSP.Routing.StoredRoutingStretch

/-! Final dictionary and certificate identifiers are actual retained arrays.
Walk-existence certificates never participate in a runtime branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

 def FinalRouteValidity (G : PivotGraph) (best : Fin G.M→Fin G.M)
    (result : (Fin G.M→ℕ)×List ℝ) : Prop :=
  let dictionary := (buildDictionary result.2).val
  ∀e,∃ (h1 : result.1 (best e)<result.2.length)
    (h2 : dictionary.2 ⟨result.1 (best e),h1⟩<dictionary.1.length),
    let value := dictionary.1[dictionary.2 ⟨result.1 (best e),h1⟩]'h2
    value∈Set.range G.a ∧ value≤G.a e ∧∃walk : G.Walk (G.u e) (G.v e),walk.len≤certP G*value

noncomputable def buildStoredRoutePostprocessing (G : PivotGraph) (best : Fin G.M→Fin G.M)
    (result : (Fin G.M→ℕ)×List ℝ) (valid : FinalRouteValidity G best result) : Comp (RouteCertificate G) := by
  let stretch := buildStoredRoutingStretch G
  let dictionary := buildDictionary result.2
  let bounds : ∀e,∃h1 : result.1 (best e)<result.2.length,
      dictionary.val.2 ⟨result.1 (best e),h1⟩<dictionary.val.1.length :=
    fun e =>⟨(valid e).choose,(valid e).choose_spec.choose⟩
  let indices := buildStoredCertificateIndices best result.1 dictionary.val.2 bounds
  have indexValue : ∀e,(indices.val e).val=dictionary.val.2 ⟨result.1 (best e),(valid e).choose⟩ := by
    intro e
    rw [buildStoredCertificateIndices_val]
    rfl
  let output : RouteCertificate G := {
    pCeil := stretch.val.pCeil
    P_ge_one := by rw [stretch.val.property];exact certP_ge_one G
    dict := dictionary.val.1
    dict_sorted := (buildDictionary_spec result.2).1
    certIdx := indices.val
    mem_range := by
      intro e
      simpa only [indexValue e] using (valid e).choose_spec.choose_spec.1
    le_weight := by
      intro e
      simpa only [indexValue e] using (valid e).choose_spec.choose_spec.2.1
    exists_walk := by
      intro e
      simpa only [indexValue e,stretch.val.property] using (valid e).choose_spec.choose_spec.2.2 }
  exact ⟨output,stretch.trace++dictionary.trace++indices.trace⟩

 theorem buildStoredRoutePostprocessing_cost (G : PivotGraph) (best : Fin G.M→Fin G.M)
    (result : (Fin G.M→ℕ)×List ℝ) (valid : FinalRouteValidity G best result) :
    (buildStoredRoutePostprocessing G best result valid).cost=
      (buildStoredRoutingStretch G).cost+(buildDictionary result.2).cost+5*G.M := by
  simp only [buildStoredRoutePostprocessing,Comp.cost,List.length_append]
  congr 1
  exact buildStoredCertificateIndices_cost _ _ _ _

@[simp] theorem buildStoredRoutePostprocessing_P (G : PivotGraph) (best : Fin G.M→Fin G.M)
    (result : (Fin G.M→ℕ)×List ℝ) (valid : FinalRouteValidity G best result) :
    (buildStoredRoutePostprocessing G best result valid).val.P=certP G :=
  (buildStoredRoutingStretch G).val.property

@[simp] theorem buildStoredRoutePostprocessing_dict (G : PivotGraph) (best : Fin G.M→Fin G.M)
    (result : (Fin G.M→ℕ)×List ℝ) (valid : FinalRouteValidity G best result) :
    (buildStoredRoutePostprocessing G best result valid).val.dict=(buildDictionary result.2).val.1 := rfl
/-- Empty instances retain the same explicitly materialized stretch cache. -/
noncomputable def buildStoredEmptyRouteCertificate (G : PivotGraph) (empty : G.M=0) :
    Comp (RouteCertificate G) :=
  Comp.bind (buildStoredRoutingStretch G) fun stretch =>Comp.pure {
    pCeil := stretch.pCeil
    P_ge_one := by rw [stretch.property];exact certP_ge_one G
    dict := []
    dict_sorted := List.Pairwise.nil
    certIdx := fun e =>False.elim (by have := e.isLt;omega)
    mem_range := fun e =>False.elim (by have := e.isLt;omega)
    le_weight := fun e =>False.elim (by have := e.isLt;omega)
    exists_walk := fun e =>False.elim (by have := e.isLt;omega) }

@[simp] theorem buildStoredEmptyRouteCertificate_P (G : PivotGraph) (empty : G.M=0) :
    (buildStoredEmptyRouteCertificate G empty).val.P=certP G :=
  (buildStoredRoutingStretch G).val.property

@[simp] theorem buildStoredEmptyRouteCertificate_dict (G : PivotGraph) (empty : G.M=0) :
    (buildStoredEmptyRouteCertificate G empty).val.dict=[] := rfl

 theorem buildStoredEmptyRouteCertificate_cost (G : PivotGraph) (empty : G.M=0) :
    (buildStoredEmptyRouteCertificate G empty).cost=(buildStoredRoutingStretch G).cost := by
  simp only [buildStoredEmptyRouteCertificate,Comp.bind_cost',Comp.pure_cost,Nat.add_zero]

end SSSP.Routing
