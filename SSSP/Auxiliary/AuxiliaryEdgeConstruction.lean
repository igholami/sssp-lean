import SSSP.Auxiliary.AuxGraphConstruction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

theorem buildInterownerEdgeArray_cost (owner : Fin G.n → Fin G.n)
    (ho : ∀v, owner v = D.owner v) :
    (buildInterownerEdgeArray D owner ho).cost ≤ 1+6*G.m := by
  have h := collectInterownerEdges_cost owner (List.finRange G.m) #[]
  simp only [buildInterownerEdgeArray,Comp.cost,List.length_append]
  change 1+(collectInterownerEdges owner (List.finRange G.m) #[]).cost ≤ _
  simpa only [List.length_finRange] using Nat.add_le_add_left h 1

theorem buildAuxEdgeTables_cost (pivots : Fin G.n → Bool)
    (hp : ∀v, pivots v=true ↔ v∈D.A)
    (forestEdges : List (Fin G.m)) (hf : forestEdges.toFinset = T.edges \ D.cutEdges)
    (interowner : InterownerEdgeArray D) (detours : AuxDetourDictionary cert)
    (vertices : AuxVertexPacking D) :
    (buildAuxEdgeTables D cert pivots hp forestEdges hf interowner detours vertices).cost =
      2*G.m+forestEdges.length+3*(projectedPivotGraph D).M := by
  simp only [buildAuxEdgeTables,Comp.cost,List.length_append]
  change (buildIndexMembership forestEdges).cost + (buildPhysicalCertNames D cert interowner).cost = _
  rw [buildIndexMembership_cost,buildPhysicalCertNames_cost]
  omega

/-- Retained arrays constructed by the post-routing physical auxiliary-graph pass. -/
structure ConstructedAuxGraph where
  tables : AuxEdgeTables D cert
  graph : AuxGraphStorage D cert tables

/-- Build dense auxiliary vertices, dictionary detours, dense original-edge indices,
physical certificate-name and forest tables, retained edges, and incidence lists.
The exponent is the integer exponent attached to the routing certificate. -/
noncomputable def constructAuxiliaryGraph
    (pivots : Fin G.n → Bool) (hp : ∀v, pivots v=true ↔ v∈D.A)
    (forestEdges : List (Fin G.m)) (hf : forestEdges.toFinset = T.edges \ D.cutEdges)
    (exponent : ℕ) (hP : cert.P=(2:ℝ)^exponent) : Comp (ConstructedAuxGraph D cert) := by
  let vertices := buildAuxVertexPacking D pivots hp
  let detours := buildAuxDetourDictionary cert exponent hP
  let interowner := buildInterownerEdgeArray D D.owner (fun _ => rfl)
  let tables := buildAuxEdgeTables D cert pivots hp forestEdges hf interowner.val detours.val vertices.val
  let graph := buildAuxGraphStorage D cert tables.val
  exact {
    val := ⟨tables.val,graph.val⟩
    trace := vertices.trace ++ detours.trace ++ interowner.trace ++ tables.trace ++ graph.trace
  }

theorem constructAuxiliaryGraph_cost
    (pivots : Fin G.n → Bool) (hp : ∀v, pivots v=true ↔ v∈D.A)
    (forestEdges : List (Fin G.m)) (hf : forestEdges.toFinset = T.edges \ D.cutEdges)
    (exponent : ℕ) (hP : cert.P=(2:ℝ)^exponent) :
    (constructAuxiliaryGraph D cert pivots hp forestEdges hf exponent hP).cost ≤
      12*G.n+43*G.m+forestEdges.length+3*(projectedPivotGraph D).M+
      auxN D+7*(auxMultigraph D cert).m+(5*exponent+4)*cert.dict.length+4 := by
  have hv := buildAuxVertexPacking_cost D pivots hp
  have hd := buildAuxDetourDictionary_cost cert exponent hP
  have hi := buildInterownerEdgeArray_cost D D.owner (fun _ => rfl)
  have ht := buildAuxEdgeTables_cost D cert pivots hp forestEdges hf
    (buildInterownerEdgeArray D D.owner (fun _ => rfl)).val
    (buildAuxDetourDictionary cert exponent hP).val (buildAuxVertexPacking D pivots hp).val
  have hg := buildAuxGraphStorage_cost D cert
    (buildAuxEdgeTables D cert pivots hp forestEdges hf
      (buildInterownerEdgeArray D D.owner (fun _ => rfl)).val
      (buildAuxDetourDictionary cert exponent hP).val (buildAuxVertexPacking D pivots hp).val).val
  simp only [constructAuxiliaryGraph,Comp.cost,List.length_append]
  change (buildAuxVertexPacking D pivots hp).cost +
    (buildAuxDetourDictionary cert exponent hP).cost +
    (buildInterownerEdgeArray D D.owner (fun _ => rfl)).cost +
    (buildAuxEdgeTables D cert pivots hp forestEdges hf _ _ _).cost +
    (buildAuxGraphStorage D cert _).cost ≤ _
  omega
end SSSP.Auxiliary
