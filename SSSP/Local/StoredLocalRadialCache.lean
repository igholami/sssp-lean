import SSSP.Local.StoredLocalRadialCost
import SSSP.Local.StoredRadialTableCache

/-! Retain native tables and their actual shell grids in the owner pipeline. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def buildOwnerStoredRadialCache {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    Comp (StoredRadialTableCache (localRadialParams G T data.decomp)) :=
  Comp.bind (buildOwnerStoredBottleneck data howner hpivots G.n) fun index =>
  Comp.bind (buildStoredLocalRadialInput data index) fun input =>
    buildStoredRadialTableCache (localRadialParams G T data.decomp) input

theorem buildOwnerStoredRadialCache_cost_eq {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (buildOwnerStoredRadialCache data howner hpivots).cost=(buildOwnerStoredRadialTables data howner hpivots).cost := by
  simp only [buildOwnerStoredRadialCache,buildOwnerStoredRadialTables,Comp.bind_cost',
    buildStoredRadialTableCache_cost_eq]

structure StoredLocalRadialCacheResult (G : PosGraph) (T : SpanningTree G.toMultigraph) where
  owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)
  cache : StoredRadialTableCache (localRadialParams G T owners.decomp)

noncomputable def buildStoredLocalRadialCache (G : PosGraph) (T : SpanningTree G.toMultigraph) :
    Comp (StoredLocalRadialCacheResult G T) := by
  have hb : 1≤localB G.n := one_le_pow₀ (L_ge_one G.n)
  let owners := buildOwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  let cache := buildOwnerStoredRadialCache owners.val
    (constructedOwner_owner_eq _ _ _ hb) (constructedOwner_pivots _ _ _ hb)
  exact {val:=⟨owners.val,cache.val⟩,trace:=owners.trace++cache.trace}

theorem buildStoredLocalRadialCache_cost_eq (G : PosGraph) (T : SpanningTree G.toMultigraph) :
    (buildStoredLocalRadialCache G T).cost=(buildStoredLocalRadial G T).cost := by
  unfold buildStoredLocalRadialCache buildStoredLocalRadial
  simp only [Comp.cost,List.length_append]
  change _+(buildOwnerStoredRadialCache _ _ _).cost=_+(buildOwnerStoredRadialTables _ _ _).cost
  rw [buildOwnerStoredRadialCache_cost_eq]

theorem buildStoredLocalRadialCache_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hlarge : 2*(L G.n)^4<G.n) :
    ((buildStoredLocalRadialCache G T).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+101000)*(G.n : ℝ)+
      (20*(treeQueryOverhead : ℝ)+217)*((reducedGraph G T).m : ℝ)+120*(G.n : ℝ)*tau G.n+10 := by
  rw [buildStoredLocalRadialCache_cost_eq]
  exact buildStoredLocalRadial_cost G T hlarge

end SSSP.Local
