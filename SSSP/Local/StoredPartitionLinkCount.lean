import SSSP.Local.StoredPartitionForestHierarchy

/-! The executed generic partition hierarchy stores exactly one physical link
for each retained state-graph arc. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation

 theorem buildPartitionHierarchyFromForest_links_length {phys : Multigraph} (D : StateGraph phys)
    (data : PartitionAtomData D) {k : ℕ} (F : RootedForest k) (height : Fin k→ℝ)
    (partLeaf : Fin data.numParts→Fin k) (certificate : PartitionForestCertificate data F height partLeaf) :
    (buildPartitionHierarchyFromForest D data F height partLeaf certificate).val.links.length=D.M := by
  change (buildPhysicalArcLinks D).val.length=D.M
  rw [buildPhysicalArcLinks_val]
  simp only [allArcLinks,List.length_map,List.length_finRange]
end SSSP.Local
