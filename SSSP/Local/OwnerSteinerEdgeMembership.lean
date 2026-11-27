import SSSP.Local.OwnerSteinerEdgeGeometry
import SSSP.Local.OwnerMarkedSubtreeSeparation

/-! Exact justification for the numeric active-parent-edge test used by the
retained degree accumulator. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : PosGraph} (T : SpanningTree G.toMultigraph) (b : ℕ)

 theorem steiner_edge_iff_marked_path (x y : Fin G.n) (e : Fin G.m)
    (member : e∈T.edges) (step : G.toMultigraph.EdgeStep x y e) :
    (x∈steinerSet G T b ∧y∈steinerSet G T b) ↔
      ∃a∈markSetA0 G T b,∃c∈markSetA0 G T b,e∈(treePath T a c).edgeList :=by
  constructor
  · rintro ⟨hx,hy⟩
    exact steiner_adjacent_has_marked_path T b x y e member step hx hy
  · rintro ⟨a,ha,c,hc,path⟩
    have endpoints:=walk_endpoints_mem_support (treePath T a c) path
    have both : x∈(treePath T a c).support ∧y∈(treePath T a c).support :=by
      rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact endpoints
      · exact endpoints.symm
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,c,hc,both.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,c,hc,both.2⟩⟩

 theorem parent_count_proper_iff_steiner (root child parent : Fin G.n) (e : Fin G.m)
    (member : e∈T.edges) (step : G.toMultigraph.EdgeStep child parent e)
    (parentEq : (rootedOfTree T root).parent child=some parent) (marks : Fin G.n→Bool)
    (markSpec : ∀u,marks u=true ↔u∈markSetA0 G T b) :
    (0<markedSubtreeCount (rootedOfTree T root) marks child ∧
      markedSubtreeCount (rootedOfTree T root) marks child<markedSubtreeCount (rootedOfTree T root) marks root) ↔
      child∈steinerSet G T b ∧parent∈steinerSet G T b :=by
  rw [markedSubtreeCount_proper_iff,(steiner_edge_iff_marked_path T b child parent e member step)]
  constructor
  · rintro ⟨⟨a,ha,inside⟩,⟨c,hc,outside⟩⟩
    refine ⟨a,(markSpec a).mp ha,c,(markSpec c).mp hc,?_⟩
    exact (parentEdge_in_path_iff_separated T root child parent a c e member step parentEq).mpr
      (Or.inl ⟨inside,outside⟩)
  · rintro ⟨a,ha,c,hc,path⟩
    have separated:=(parentEdge_in_path_iff_separated T root child parent a c e member step parentEq).mp path
    rcases separated with ⟨inside,outside⟩|⟨outside,inside⟩
    · exact ⟨⟨a,(markSpec a).mpr ha,inside⟩,⟨c,(markSpec c).mpr hc,outside⟩⟩
    · exact ⟨⟨c,(markSpec c).mpr hc,inside⟩,⟨a,(markSpec a).mpr ha,outside⟩⟩

end SSSP.Local
