import SSSP.Outer.PreparedNumericOuterForest
import SSSP.Outer.StoredNumericNormalizedCertificate
import SSSP.Outer.StoredNumericReferenceAtomCertificate
import SSSP.Outer.StoredNumericGraftedPairSemantics

/-! End-to-end correctness of the actual numeric forest and actual atom cache.
The paper algorithm is used only as an erased proof reference; runtime arrays
come exclusively from the retained numeric constructors. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildStoredNumericGlobalEvents buildOuterGlobalEvents buildClassedJoinForest
  buildStoredNumericGlobalClassForest buildOuterGlobalClassForest buildOuterGraftedForest
  buildStoredNumericNormalizedForest buildStoredNumericGraftedForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {source : PreparedNumericOuterPartitionSource columns base}
  {cuts : List (Fin G.m)} {hcuts : ∀e∈cuts,e∈D.cutEdges}

 theorem PreparedNumericOuterForest.certificate (out : PreparedNumericOuterForest source cuts hcuts)
    (hcomplete : ∀e∈D.cutEdges,e∈cuts) :
    PartitionForestCertificate source.parts.atoms out.forest.result.forest out.forest.result.height
      (fun p =>out.forest.result.terminalLeaf (PreparedNumericPartitionAtoms.partEquiv source.grid source.parts p)) := by
  cases out with
  | mk global global_eq forest forest_eq =>
    subst global
    let paperGlobal := numericForestPaperGlobal source.grid source.parts.partData cuts hcuts
    let reference := (buildOuterGraftedForest paperGlobal).val
    have sourcePair := numericGraftedForest_weighted_pair source.grid source.parts.partData cuts hcuts hcomplete forest.source
    have referenceCertificate := PreparedNumericPartitionAtoms.reference_partition_certificate source.grid source.parts cuts hcuts hcomplete reference
    apply forest.partition_certificate source.parts.atoms
      (PreparedNumericPartitionAtoms.partEquiv source.grid source.parts)
      (PreparedNumericPartitionAtoms.partEquiv_partOf source.grid source.parts) sourcePair
      reference.expansion.result.forest reference.expansion.result.height
      (fun p =>reference.expansion.result.terminalLeaf (PreparedNumericPartitionAtoms.partEquiv source.grid source.parts p))
      referenceCertificate
    intro p q
    exact (forest.bottleneck _ _).trans (numericGraftedForest_query_eq source.grid source.parts.partData cuts hcuts
      forest.source reference (PreparedNumericPartitionAtoms.partEquiv source.grid source.parts p)
        (PreparedNumericPartitionAtoms.partEquiv source.grid source.parts q))
end SSSP.Outer
