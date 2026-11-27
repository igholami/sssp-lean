import SSSP.Local.StoredPartitionForestHierarchy
import SSSP.Local.ForestLeafBottleneckBound

/-! Atom cutoffs transfer by exact terminal queries. A first-parent query
witness is a structural property of the actual pruned forest, not an assumed
hierarchy conclusion or operation count. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

 theorem atomCutoff_le_parent_of_queries {phys : Multigraph} {D : StateGraph phys}
    (data : PartitionAtomData D) {k r : ℕ}
    (reference : RootedForest r) (referenceHeight : Fin r→ℝ) (referenceLeaf : Fin data.numParts→Fin r)
    (certificate : PartitionForestCertificate data reference referenceHeight referenceLeaf)
    (F : RootedForest k) (height : Fin k→ℝ) (leaf : Fin data.numParts→Fin k)
    (parent_witness : ∀q p,F.parent (leaf q)=some p →
      ∃v,v≠q ∧ F.lca (leaf q) (leaf v)=some p)
    (queries : ∀u v,forestBottleneckValue F height leaf u v=
      forestBottleneckValue reference referenceHeight referenceLeaf u v)
    (q : Fin data.numParts) (hq : data.isAtom q=true) (p : Fin k) (hp : F.parent (leaf q)=some p) :
    data.atomCutoff q hq≤height p := by
  by_contra hcut
  have below : height p<data.atomCutoff q hq := lt_of_not_ge hcut
  obtain ⟨v,hne,hlca⟩ := parent_witness q p hp
  have hleaves : referenceLeaf q≠referenceLeaf v := by
    intro same
    exact hne (certificate.partLeaf_injective same).symm
  have bound := forestBottleneck_gt_of_leaf_parents reference referenceHeight referenceLeaf
    certificate.height_parent q v hleaves (certificate.partLeaf_is_leaf q) (height p)
    (fun node hnode =>below.trans_le (certificate.atom_cutoff_le_parent q hq node hnode))
  rw [←queries q v] at bound
  simp only [forestBottleneckValue,hlca] at bound
  exact (lt_irrefl _) bound
end SSSP.Local
