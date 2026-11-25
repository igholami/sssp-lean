import SSSP.Local.SeededOwnerLabels
import SSSP.Primitives.EdgeSearchNetwork

/-! The owner labels computed by the shared forest traversal are the unique
pivots in the retained tree components. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)

theorem ownerForestCover (edges : List (Fin G.m))
    (he : edges.toFinset = ownerEdgeSet G T (pivotSetA G T b))
    (network : EdgeSearchNetwork G.toMultigraph edges) (seeds : List (Fin G.n))
    (hs : ∀ v, v ∈ seeds ↔ v ∈ pivotSetA G T b) :
    ∀ v, ∃ s ∈ seeds, network.graph.Reachable s v := by
  intro v
  refine ⟨ownerOf G T b v,(hs _).mpr (ownerOf_mem_A G T b v),?_⟩
  apply network.reachable_of_reachableIn
  rw [he]
  exact reachableIn_symm (ownerOf_reachable G T b v)

noncomputable def labelOwnerForest (edges : List (Fin G.m))
    (he : edges.toFinset = ownerEdgeSet G T (pivotSetA G T b))
    (network : EdgeSearchNetwork G.toMultigraph edges) (seeds : List (Fin G.n))
    (hs : ∀ v, v ∈ seeds ↔ v ∈ pivotSetA G T b) : Comp (Fin G.n → Fin G.n) :=
  buildSeededOwnerLabels network.graph seeds (ownerForestCover G T b edges he network seeds hs)

theorem labelOwnerForest_correct (edges : List (Fin G.m))
    (he : edges.toFinset = ownerEdgeSet G T (pivotSetA G T b))
    (network : EdgeSearchNetwork G.toMultigraph edges) (seeds : List (Fin G.n))
    (hs : ∀ v, v ∈ seeds ↔ v ∈ pivotSetA G T b) :
    (labelOwnerForest G T b edges he network seeds hs).val = ownerOf G T b := by
  apply buildSeededOwnerLabels_correct
  · intro s hseed
    exact ownerOf_self_of_mem_A G T b ((hs s).mp hseed)
  · intro p v hv
    obtain ⟨e,he',hstep⟩ := (network.adj_mem p v).mp hv
    have hed : e ∈ ownerEdgeSet G T (pivotSetA G T b) := by
      rw [← he]
      exact List.mem_toFinset.mpr he'
    apply (ownerOf_eq_iff_reachable G T b v p).mpr
    exact reachableIn_of_edge hed (G.toMultigraph.edgeStep_symm hstep)

theorem labelOwnerForest_cost (edges : List (Fin G.m))
    (he : edges.toFinset = ownerEdgeSet G T (pivotSetA G T b))
    (network : EdgeSearchNetwork G.toMultigraph edges) (seeds : List (Fin G.n))
    (hs : ∀ v, v ∈ seeds ↔ v ∈ pivotSetA G T b)
    (hnd : edges.Nodup) (hsnd : seeds.Nodup) :
    (labelOwnerForest G T b edges he network seeds hs).cost ≤ 45 * G.n + 1 := by
  have hlen : edges.length ≤ G.n := by
    have hcard : edges.toFinset.card ≤ T.edges.card := by
      rw [he]
      exact Finset.card_le_card (Finset.sdiff_subset)
    rw [List.toFinset_card_of_nodup hnd] at hcard
    have ht := T.card_edges G.n_pos
    omega
  have hseedlen : seeds.length ≤ G.n := by
    simpa only [Fintype.card_fin] using hsnd.length_le_card
  have hc := buildSeededOwnerLabels_cost network.graph seeds
    (ownerForestCover G T b edges he network seeds hs)
  change (labelOwnerForest G T b edges he network seeds hs).cost ≤
    34 * G.n + seeds.length + 5 * (2 * edges.length) + 1 at hc
  omega

end SSSP.Local
