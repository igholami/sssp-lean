import SSSP.Local.StoredLocalRadialConstruction
import SSSP.Local.StoredPivotBottleneckCost

/-! Linear local bottleneck preprocessing, with explicit complete radial-table cost. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem retained_pivot_count {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerConstructionData G T b) : data.pivotVertices.length=data.decomp.A.card := by
  have hs : data.pivotVertices.toFinset=data.decomp.A := by
    ext v
    simpa only [List.mem_toFinset] using data.pivotVertices_mem v
  rw [←hs,List.toFinset_card_of_nodup data.pivotVertices_nodup]

theorem buildOwnerStoredBottleneck_local_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hlarge : 2*(L G.n)^4<G.n) :
    (buildOwnerStoredBottleneck data howner hpivots G.n).cost≤100000*G.n := by
  have hc:=OwnerDecomp.buildStoredPivotBottleneck_cost data.decomp data.assignment.corridors
    data.pivotVertices data.pivotVertices_nodup hpivots data.assignment.owner howner
    (by intro v;rw [howner];exact (data.pivotVertices_mem _).mpr (data.decomp.owner_mem_A v)) G.n
  change (buildOwnerStoredBottleneck data howner hpivots G.n).cost≤_ at hc
  have hn : 1≤data.pivotVertices.length := by
    have hv:=data.decomp.owner_mem_A (reducedGraph G T).defaultRoot
    have he:= (data.pivotVertices_mem _).mpr hv
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem he)
  have hAN : data.pivotVertices.length≤G.n := by
    rw [retained_pivot_count]
    simpa only [Fintype.card_fin,reducedGraph_n] using (Finset.card_le_univ data.decomp.A)
  have hcard : data.pivotVertices.length≤2*(1+G.n/(L G.n)^4) := by
    rw [retained_pivot_count]
    exact data.decomp.A_card_le
  exact hc.trans (OwnerDecomp.pivotBottleneckWork_local_linear G.n data.pivotVertices.length
    G.n_pos hn hAN hcard hlarge)

theorem buildOwnerStoredRadialTables_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hlarge : 2*(L G.n)^4<G.n) :
    ((buildOwnerStoredRadialTables data howner hpivots).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+100200)*(G.n : ℝ)+
      (20*(treeQueryOverhead : ℝ)+217)*((reducedGraph G T).m : ℝ)+
      120*(G.n : ℝ)*tau G.n+10 := by
  let index:=buildOwnerStoredBottleneck data howner hpivots G.n
  let input:=buildStoredLocalRadialInput data index.val
  let tables:=buildStoredRadialTables (localRadialParams G T data.decomp) input.val
  have h1 : (index.cost : ℝ)≤100000*(G.n : ℝ) := by
    exact_mod_cast buildOwnerStoredBottleneck_local_cost data howner hpivots hlarge
  have h2 : (input.cost : ℝ)≤(20*(treeQueryOverhead : ℝ)+17)*((reducedGraph G T).m : ℝ) := by
    exact_mod_cast buildStoredLocalRadialInput_cost data index.val
  have h3:=buildStoredRadialTables_cost (localRadialParams G T data.decomp) input.val
  change (tables.cost : ℝ)≤(40*(localLogK (localB G.n) : ℝ)+200)*(G.n : ℝ)+
    200*((reducedGraph G T).m : ℝ)+120*(G.n : ℝ)*tau G.n+10 at h3
  simp only [buildOwnerStoredRadialTables,Comp.bind_cost']
  change ((index.cost+(input.cost+tables.cost) : ℕ) : ℝ)≤_
  push_cast
  nlinarith

structure StoredLocalRadialResult (G : PosGraph) (T : SpanningTree G.toMultigraph) where
  owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)
  tables : StoredRadialTables (localRadialParams G T owners.decomp)

/-- Complete construction: actual owner/radius arrays, compressed-pivot bottleneck
index, macro flags, near components/forest, shell grids, and native classifications. -/
noncomputable def buildStoredLocalRadial (G : PosGraph) (T : SpanningTree G.toMultigraph) :
    Comp (StoredLocalRadialResult G T) := by
  have hb : 1≤localB G.n := by
    unfold localB
    exact one_le_pow₀ (L_ge_one G.n)
  let owners:=buildOwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  let tables:=buildOwnerStoredRadialTables owners.val
    (constructedOwner_owner_eq _ _ _ hb) (constructedOwner_pivots _ _ _ hb)
  exact {val :=⟨owners.val,tables.val⟩,trace :=owners.trace++tables.trace}

theorem buildStoredLocalRadial_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hlarge : 2*(L G.n)^4<G.n) :
    ((buildStoredLocalRadial G T).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+101000)*(G.n : ℝ)+
      (20*(treeQueryOverhead : ℝ)+217)*((reducedGraph G T).m : ℝ)+
      120*(G.n : ℝ)*tau G.n+10 := by
  have hb : 1≤localB G.n := by
    unfold localB
    exact one_le_pow₀ (L_ge_one G.n)
  let owners:=buildOwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  let tables:=buildOwnerStoredRadialTables owners.val
    (constructedOwner_owner_eq _ _ _ hb) (constructedOwner_pivots _ _ _ hb)
  have ho : (owners.cost : ℝ)≤800*(G.n : ℝ) := by
    exact_mod_cast buildOwnerConstructionData_cost (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  have ht:=buildOwnerStoredRadialTables_cost owners.val
    (constructedOwner_owner_eq _ _ _ hb) (constructedOwner_pivots _ _ _ hb) hlarge
  change (tables.cost : ℝ)≤_ at ht
  unfold buildStoredLocalRadial
  simp only [Comp.cost,List.length_append]
  change ((owners.cost+tables.cost : ℕ) : ℝ)≤_
  push_cast
  linarith

end SSSP.Local
