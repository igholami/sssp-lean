import SSSP.Local.ForestBottleneckCore
import SSSP.Local.StoredPartitionForestHierarchy
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation

 theorem ForestBottleneckSpec.partition {phys : Multigraph} {D : StateGraph phys}
    (data : PartitionAtomData D) {k : ℕ} {F : RootedForest k} {height : Fin k → ℝ}
    {partLeaf : Fin data.numParts → Fin k}
    (spec : ForestBottleneckSpec D F height (fun s => partLeaf (data.partOf s)))
    (injective : Function.Injective partLeaf) (terminal : ∀p u,F.parent u≠some (partLeaf p))
    (degree : ∀u,(∀p,partLeaf p≠u) → 2≤(Finset.univ.filter fun c => F.parent c=some u).card)
    (positive : ∀u,(∀p,partLeaf p≠u) → 0<height u)
    (cutoff : ∀p hp par,F.parent (partLeaf p)=some par → data.atomCutoff p hp≤height par) :
    PartitionForestCertificate data F height partLeaf where
  toForestRankCertificate := spec.rank
  partLeaf_injective := injective
  partLeaf_is_leaf := terminal
  nonterminal_degree := degree
  height_positive := positive
  height_parent := fun u p hp => (spec.parent_strict u p hp).le
  atom_cutoff_le_parent := cutoff


end SSSP.Local
