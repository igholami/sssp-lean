import SSSP.Outer.ScalesAndSubstitution
import SSSP.Local.SubstitutionLinkBounds
import SSSP.Auxiliary.AtomLocalSetup

/-! The default outer result has a derived physical link-size bound. This does
not extend the arbitrary-backend result with an unjustified list-size promise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] constructLocalWithStoredSmall substituteAtomsUsing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
  (tables : AuxEdgeTables D cert) (tree : StoredOwnerTreeData D)
  (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v)

 theorem buildPreparedOuterPartition_links_length (ctx : OuterGridCtx D cert hmst) :
    (buildPreparedOuterPartition D cert hmst ctx).val.links.length=(outerStateGraph D cert hmst).M := by
  change (buildPhysicalArcLinks (outerStateGraph D cert hmst)).val.length=_
  rw [buildPhysicalArcLinks_val]
  simp only [allArcLinks,List.length_map,List.length_finRange]

 theorem buildOuterHierarchy_links_length :
    (buildOuterHierarchy D cert hmst tables tree coordinate hc).val.H_out.links.length≤2000*(G.m+G.n) := by
  let data := (buildPreparedOuterStateGraph (hmst:=hmst) (tables:=tables) tree coordinate hc).val
  let source := (buildPreparedNumericOuterPartitionSource data.values.numericBase.columns data.values.numericBase.witnesses).val
  let hcuts : ∀e∈tree.cuts,e∈D.cutEdges := fun e he =>by
    rw [←tree.cuts_spec]
    exact List.mem_toFinset.mpr he
  let hcomplete : ∀e∈D.cutEdges,e∈tree.cuts := fun e he =>by
    apply List.mem_toFinset.mp
    rw [tree.cuts_spec]
    exact he
  let PH := (buildPreparedNumericOuterPartitionHierarchy source tree.cuts hcuts hcomplete).val
  have hlinks : ∀H : PosGraph,(constructLocalWithStoredSmall H).val.H.links.length≤
      (constructLocalWithStoredSmall H).val.D.M := fun H =>
    (SSSP.Auxiliary.constructLocalWithStoredSmall_links_length H).le
  have hs := substituteAtomsUsing_links_le PH constructLocalWithStoredSmall hlinks
  have hp : PH.links.length=data.values.preparation.radial.state.graph.M :=
    buildPreparedNumericOuterPartitionHierarchy_links_length source tree.cuts hcuts hcomplete
  rw [hp] at hs
  have hn : data.values.preparation.radial.state.graph.N≤6*G.n := data.states_le
  have hm : data.values.preparation.radial.state.graph.M≤8*G.m+9*G.n := data.arcs_le
  change (substituteAtomsUsing PH constructLocalWithStoredSmall).val.H'.links.length≤_
  omega

end SSSP.Outer
