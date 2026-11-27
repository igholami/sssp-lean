import SSSP.Auxiliary.RadiusSeedConstruction
import SSSP.Local.SeededOwnerLabels

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (C : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))

structure RadiusTraversal where
 network : EdgeSearchNetwork (auxGraph D cert).toMultigraph C.edges
 seeds : RadiusSeedData C
 forest : SeededParents network.graph seeds.vertices
 order : ParentOrder forest.parent

noncomputable def buildRadiusTraversal (ranges : PieceRangeData D cert C) :
 Comp (RadiusTraversal C) :=
 Comp.bind (buildEdgeSearchNetwork (auxGraph D cert).toMultigraph C.edges) fun network =>
 Comp.bind (buildRadiusSeeds C ranges) fun seeds =>
 Comp.bind (buildSeededParents network.graph seeds.vertices (RadiusSeedData.cover C seeds network)) fun forest =>
 Comp.bind (buildParentOrder forest.parent forest.acyclic.choose
   (fun v p hp => (forest.acyclic.choose_spec v p hp).2)) fun order =>
 Comp.pure ⟨network,seeds,forest,order⟩

theorem RadiusTraversal.root_minimum (run : RadiusTraversal C)
 (v : Fin (auxGraph D cert).n) (hp : run.forest.parent v = none) :
 v = auxRoot D cert ∨ qIdx D cert v = 2 :=
 RadiusSeedData.minimum C run.seeds v (run.forest.roots v hp)

theorem RadiusTraversal.parent_edge (run : RadiusTraversal C)
 (v p : Fin (auxGraph D cert).n) (hp : run.forest.parent v = some p) :
 ∃ e ∈ C.edges, (auxGraph D cert).EdgeStep p v e :=
 (run.network.adj_mem p v).mp (run.forest.acyclic.choose_spec v p hp).1

theorem RadiusTraversal.parent_overlap (run : RadiusTraversal C)
 (v p : Fin (auxGraph D cert).n) (hp : run.forest.parent v = some p) :
 p ≠ auxRoot D cert ∧ v ≠ auxRoot D cert ∧ rangesOverlap D cert p v := by
 obtain ⟨e,he,hs⟩ := run.parent_edge C v p hp
 have hmem : e ∈ graphPieceEdgeSet D cert := by rw [← C.edges_spec]; exact List.mem_toFinset.mpr he
 have h := (Finset.mem_filter.mp hmem).2
 rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
 · simpa only [isGraphPieceEdge,hu,hv] using h
 · have hh : v ≠ auxRoot D cert ∧ p ≠ auxRoot D cert ∧ rangesOverlap D cert v p := by
     simpa only [isGraphPieceEdge,hu,hv] using h
   exact ⟨hh.2.1,hh.1,rangesOverlap_symm D cert hh.2.2⟩

theorem buildRadiusTraversal_cost (ranges : PieceRangeData D cert C) :
 (buildRadiusTraversal C ranges).cost ≤
 43 * (auxGraph D cert).n + 27 * C.edges.length + 1 := by
 let network := (buildEdgeSearchNetwork (auxGraph D cert).toMultigraph C.edges).val
 let seeds := (buildRadiusSeeds C ranges).val
 let forest := (buildSeededParents network.graph seeds.vertices (RadiusSeedData.cover C seeds network)).val
 have hn := buildEdgeSearchNetwork_cost (auxGraph D cert).toMultigraph C.edges
 have hs := buildRadiusSeeds_cost C ranges
 have hl := RadiusSeedData.length_le C seeds
 have hf := (seededForest_spec network.graph seeds.vertices).2.2.2.2.2.2
 have ho := buildParentOrder_cost forest.parent forest.acyclic.choose
   (fun v p hp => (forest.acyclic.choose_spec v p hp).2)
 unfold buildRadiusTraversal
 simp only [Comp.bind_cost',Comp.pure_cost]
 change (buildEdgeSearchNetwork (auxGraph D cert).toMultigraph C.edges).cost +
   ((buildRadiusSeeds C ranges).cost +
   ((seededForest network.graph seeds.vertices).cost +
   ((buildParentOrder forest.parent forest.acyclic.choose
    (fun v p hp => (forest.acyclic.choose_spec v p hp).2)).cost + 0))) ≤ _
 change (buildParentOrder forest.parent forest.acyclic.choose
   (fun v p hp => (forest.acyclic.choose_spec v p hp).2)).cost ≤
   21 * (auxGraph D cert).n + 1 at ho
 change (seededForest network.graph seeds.vertices).cost ≤
   8 * (auxGraph D cert).n + seeds.vertices.length + 5 * (2 * C.edges.length) at hf
 omega

end SSSP.Auxiliary
