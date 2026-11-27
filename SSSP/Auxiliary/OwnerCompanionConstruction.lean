import SSSP.Auxiliary.CompanionRadiusPullback
import SSSP.Auxiliary.AuxVertexPacking

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

structure OwnerCompanionConstruction (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b)
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) where
  vertices : AuxVertexPacking data.decomp
  ownerRadii : OwnerCompanionRadii G shift data
  auxiliaryRadii : AuxiliaryCompanionRadii data.decomp cert shift

/-- Construct the actual vertex cache and original-weight owner sweeps,
then pull the returned radius arrays through the returned vertex cache. -/
noncomputable def buildOwnerCompanionConstruction (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b)
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) :
    Comp (OwnerCompanionConstruction G shift data cert) := by
  let vertices := buildAuxVertexPacking data.decomp data.pivotFlags data.pivotFlags_spec
  let ownerRadii := buildOwnerCompanionRadii G shift data
  have hnone : ∀ x, (vertices.val.readOriginal x).val = none →
      x = auxRoot data.decomp cert := by
    intro x hx
    by_contra hne
    have h := vertices.val.readOriginal_nonroot x hne
    rw [h] at hx
    cases hx
  let auxiliaryRadii := buildAuxiliaryCompanionRadii G shift data cert ownerRadii.val
    vertices.val.readOriginal hnone vertices.val.readOriginal_spec
  exact { val := ⟨vertices.val,ownerRadii.val,auxiliaryRadii.val⟩
          trace := vertices.trace ++ ownerRadii.trace ++ auxiliaryRadii.trace }

theorem buildOwnerCompanionConstruction_cost (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b)
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) :
    (buildOwnerCompanionConstruction G shift data cert).cost ≤
      (buildAuxVertexPacking data.decomp data.pivotFlags data.pivotFlags_spec).cost+
        46*G.n+10*(auxGraph data.decomp cert).n+3 := by
  let vertices := buildAuxVertexPacking data.decomp data.pivotFlags data.pivotFlags_spec
  let ownerRadii := buildOwnerCompanionRadii G shift data
  have hnone : ∀ x, (vertices.val.readOriginal x).val = none →
      x = auxRoot data.decomp cert := by
    intro x hx
    by_contra hne
    have h := vertices.val.readOriginal_nonroot x hne
    rw [h] at hx
    cases hx
  have ha := buildAuxiliaryCompanionRadii_cost G shift data cert ownerRadii.val
    vertices.val.readOriginal hnone vertices.val.readOriginal_spec 3 vertices.val.readOriginal_cost
  have ho := buildOwnerCompanionRadii_cost G shift data
  unfold buildOwnerCompanionConstruction
  simp only [Comp.cost,List.length_append]
  change vertices.cost+ownerRadii.cost+
    (buildAuxiliaryCompanionRadii G shift data cert ownerRadii.val vertices.val.readOriginal
      hnone vertices.val.readOriginal_spec).cost ≤
        vertices.cost+46*G.n+10*(auxGraph data.decomp cert).n+3
  change ownerRadii.cost ≤ 46*G.n+2 at ho
  omega

theorem buildOwnerCompanionConstruction_cost_linear (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b)
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) :
    (buildOwnerCompanionConstruction G shift data cert).cost ≤ 68*G.n+4 := by
  have h := buildOwnerCompanionConstruction_cost G shift data cert
  have hv := buildAuxVertexPacking_cost data.decomp data.pivotFlags data.pivotFlags_spec
  change (buildAuxVertexPacking data.decomp data.pivotFlags data.pivotFlags_spec).cost ≤
    12*G.n+1 at hv
  have hn := auxN_le_n data.decomp
  change (auxGraph data.decomp cert).n ≤ G.n at hn
  omega

end SSSP.Auxiliary
