import SSSP.Primitives.IndexMembership
import SSSP.Auxiliary.PreprocessingEdgeScan
import SSSP.Local.OwnerConstructionData
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Build auxiliary spanning-tree membership from retained original forest
edges and the cached auxiliary-to-original edge array. -/
noncomputable def buildAuxiliaryTreeMembership
    (original : Fin (auxGraph D cert).m → Fin G.m)
    (original_spec : ∀ e, original e = auxOrigEdge D cert e)
    (retained : List (Fin G.m)) (retained_spec : retained.toFinset = T.edges \ D.cutEdges) :
    Comp {flags : Fin (auxGraph D cert).m → Bool //
      ∀ e, flags e = true ↔ e ∈ (auxMST D cert).edges} := by
  classical
  let run := buildPulledMembership original retained
  have hs : ∀ e, run.val e = true ↔ e ∈ (auxMST D cert).edges := by
    intro e
    rw [buildPulledMembership_val,original_spec]
    change auxOrigEdge D cert e ∈ retained ↔ e ∈ auxTreeEdgeSet D cert
    rw [← List.mem_toFinset,retained_spec]
    constructor
    · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    · intro h; exact (Finset.mem_filter.mp h).2
  exact {val := ⟨run.val,hs⟩,trace := run.trace}

@[simp] theorem buildAuxiliaryTreeMembership_cost
    (original : Fin (auxGraph D cert).m → Fin G.m)
    (original_spec : ∀ e, original e = auxOrigEdge D cert e)
    (retained : List (Fin G.m)) (retained_spec : retained.toFinset = T.edges \ D.cutEdges) :
    (buildAuxiliaryTreeMembership D cert original original_spec retained retained_spec).cost =
      G.m + retained.length + 4 * (auxGraph D cert).m :=
  buildPulledMembership_cost original retained

/-- Filter the already computed graph-piece edges by a cached spanning-tree
bit. The returned list is precisely the tree-piece edge set. -/
noncomputable def buildTreePieceEdgeList
    (flags : Fin (auxGraph D cert).m → Bool)
    (flags_spec : ∀ e, flags e = true ↔ e ∈ (auxMST D cert).edges)
    (graphEdges : List (Fin (auxGraph D cert).m))
    (edges_spec : graphEdges.toFinset = graphPieceEdgeSet D cert) (hnd : graphEdges.Nodup) :
    Comp {edges : List (Fin (auxGraph D cert).m) //
      edges.Nodup ∧ edges.toFinset = treePieceEdgeSet D cert} := by
  classical
  let run := scanPreprocessingEdges (fun e => Comp.emit .arrayRead (flags e)) graphEdges
  have hr : run.val = graphEdges.filter flags := by simp [run]
  have hs : run.val.toFinset = treePieceEdgeSet D cert := by
    ext e
    rw [List.mem_toFinset,hr,List.mem_filter]
    rw [← List.mem_toFinset,edges_spec,flags_spec]
    constructor
    · rintro ⟨hg,ht⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,(Finset.mem_filter.mp hg).2⟩
    · intro h
      have ht := (Finset.mem_filter.mp h).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.2⟩,ht.1⟩
  exact {val := ⟨run.val,by rw [hr]; exact hnd.filter flags,hs⟩,trace := run.trace}

theorem buildTreePieceEdgeList_cost
    (flags : Fin (auxGraph D cert).m → Bool)
    (flags_spec : ∀ e, flags e = true ↔ e ∈ (auxMST D cert).edges)
    (graphEdges : List (Fin (auxGraph D cert).m))
    (edges_spec : graphEdges.toFinset = graphPieceEdgeSet D cert) (hnd : graphEdges.Nodup) :
    (buildTreePieceEdgeList D cert flags flags_spec graphEdges edges_spec hnd).cost ≤
      3 * graphEdges.length := by
  exact scanPreprocessingEdges_cost _ _ 1 (fun e => by simp)
end SSSP.Auxiliary
