import SSSP.Local.StateGraph

/-! Local state identifiers and the current complete arc-array specification.
This module is below threshold construction in the import graph. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

noncomputable def localStateEquiv
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    StateVertex (localRadialParams G T D) ≃
      Fin (Fintype.card (StateVertex (localRadialParams G T D))) := by
  classical exact Fintype.equivFin _

noncomputable def localArcList
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    List (StateVertex (localRadialParams G T D) ×
          StateVertex (localRadialParams G T D) ×
          ArcKind (reducedGraph G T).m) :=
  ((localRadialParams G T D).card_stateArcs_le).choose.toList

theorem mem_localArcList_iff
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (x y : StateVertex (localRadialParams G T D)) (k : ArcKind (reducedGraph G T).m) :
    (x, y, k) ∈ localArcList G T D ↔ (localRadialParams G T D).HasArc x y k := by
  unfold localArcList
  rw [Finset.mem_toList]
  exact ((localRadialParams G T D).card_stateArcs_le).choose_spec.1 x y k

theorem localArcList_length_le
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (localArcList G T D).length ≤ 8 * G.m + 2 * G.n := by
  unfold localArcList
  rw [Finset.length_toList]
  have h1 := ((localRadialParams G T D).card_stateArcs_le).choose_spec.2
  have hm_le : (reducedGraph G T).m ≤ G.m := by
    change (reducedEdgeList G T).length ≤ G.m
    calc (reducedEdgeList G T).length
        ≤ (List.finRange G.m).length := List.length_filter_le _ _
      _ = G.m := List.length_finRange
  change _ ≤ 8 * (reducedGraph G T).m + 2 * G.n at h1
  omega


end SSSP.Local
