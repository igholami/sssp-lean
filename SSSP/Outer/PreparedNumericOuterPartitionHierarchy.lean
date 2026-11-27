import SSSP.Outer.PreparedNumericOuterCertificate
import SSSP.Local.StoredPartitionLinkCount

/-! The actual numeric forest and actual atom provider feed the implemented
rank/link hierarchy constructor. No semantic hierarchy or event budget is run. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (source : PreparedNumericOuterPartitionSource columns base)
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) (hcomplete : ∀e∈D.cutEdges,e∈cuts)

noncomputable def buildPreparedNumericOuterPartitionHierarchy : Comp (PartitionHierarchy prep.radial.state.graph) :=
  Comp.bind (buildPreparedNumericOuterForest source cuts hcuts) fun forest =>
    buildPartitionHierarchyFromForest prep.radial.state.graph source.parts.atoms forest.forest.result.forest
      forest.forest.result.height
      (fun p =>forest.forest.result.terminalLeaf (PreparedNumericPartitionAtoms.partEquiv source.grid source.parts p))
      (forest.certificate hcomplete)

 theorem buildPreparedNumericOuterPartitionHierarchy_cost :
    (buildPreparedNumericOuterPartitionHierarchy source cuts hcuts hcomplete).cost≤
      (buildPreparedNumericOuterForest source cuts hcuts).cost+70000*(prep.radial.state.graph.N+prep.radial.state.graph.M+1) := by
  rw [buildPreparedNumericOuterPartitionHierarchy,Comp.bind_cost']
  have h := buildPartitionHierarchyFromForest_cost_le prep.radial.state.graph source.parts.atoms
    (buildPreparedNumericOuterForest source cuts hcuts).val.forest.result.forest
    (buildPreparedNumericOuterForest source cuts hcuts).val.forest.result.height
    (fun p =>(buildPreparedNumericOuterForest source cuts hcuts).val.forest.result.terminalLeaf
      (PreparedNumericPartitionAtoms.partEquiv source.grid source.parts p))
    ((buildPreparedNumericOuterForest source cuts hcuts).val.certificate hcomplete)
  omega

 theorem buildPreparedNumericOuterPartitionHierarchy_links_length :
    (buildPreparedNumericOuterPartitionHierarchy source cuts hcuts hcomplete).val.links.length=prep.radial.state.graph.M := by
  rw [buildPreparedNumericOuterPartitionHierarchy,Comp.bind_val']
  exact buildPartitionHierarchyFromForest_links_length _ _ _ _ _ _

 theorem buildPreparedNumericOuterPartitionHierarchy_atoms_lt :
    let PH := (buildPreparedNumericOuterPartitionHierarchy source cuts hcuts hcomplete).val
    ∀(p : Fin PH.numParts) (hp : PH.isAtom p=true),(PH.atom p hp).graph.n<b := by
  intro PH p hp
  exact PreparedNumericPartitionAtoms.atoms_lt source.grid source.parts p hp

 theorem buildPreparedNumericOuterPartitionHierarchy_c0 :
    (buildPreparedNumericOuterPartitionHierarchy source cuts hcuts hcomplete).val.c0=2 := rfl
end SSSP.Outer
