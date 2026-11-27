import SSSP.Outer.StoredMacroFreeWeightedWalks

/-! Reverse weighted adjacency built from the same retained numeric rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data)

noncomputable def buildStoredReverseMacroFreeWeightedGraph : Comp WeightedDigraph :=
  Comp.bind (readStoredMacroFreeRows network (List.finRange network.arcs.size)) fun rows =>
    buildWeightedGraph StoredAugmentedArc.target StoredAugmentedArc.source StoredAugmentedArc.length rows
      (fun row _ => row.length_eq.symm ▸ augArcLen_nonneg D cert hmst row.kind)

noncomputable abbrev storedReverseMacroFreeWeightedGraph : WeightedDigraph :=
  (buildStoredReverseMacroFreeWeightedGraph network).val

theorem buildStoredReverseMacroFreeWeightedGraph_cost :
    (buildStoredReverseMacroFreeWeightedGraph network).cost ≤ data.size+12*network.arcs.size := by
  have hr := readStoredMacroFreeRows_cost network (List.finRange network.arcs.size)
  have hl := readStoredMacroFreeRows_length network (List.finRange network.arcs.size)
  simp only [List.length_finRange] at hr hl
  rw [buildStoredReverseMacroFreeWeightedGraph,Comp.bind_cost',buildWeightedGraph_cost]
  omega

theorem storedReverseMacroFreeWeightedGraph_transpose (u v : Fin data.size) (w : ℝ) :
    (v,w)∈(storedReverseMacroFreeWeightedGraph network).adj u ↔
      (u,w)∈(storedMacroFreeWeightedGraph network).adj v := by
  change (v,w)∈(buildWeightedGraph StoredAugmentedArc.target StoredAugmentedArc.source
    StoredAugmentedArc.length (readStoredMacroFreeRows network (List.finRange network.arcs.size)).val
    (fun row _ => row.length_eq.symm ▸ augArcLen_nonneg D cert hmst row.kind)).val.adj u ↔
      (u,w)∈(buildWeightedGraph StoredAugmentedArc.source StoredAugmentedArc.target
        StoredAugmentedArc.length (readStoredMacroFreeRows network (List.finRange network.arcs.size)).val
        (fun row _ => row.length_eq.symm ▸ augArcLen_nonneg D cert hmst row.kind)).val.adj v
  rw [buildWeightedGraph_mem,buildWeightedGraph_mem]
  constructor <;> rintro ⟨row,hr,hs,ht,hw⟩ <;> exact ⟨row,hr,ht,hs,hw⟩

end SSSP.Outer
