import SSSP.Outer.OwnerCoordinateProvider

/-! Owner-coordinate execution on the retained scaled physical graph. The
original-weight companion sweep uses the original input and retained owner
arrays; all subsequent graph constructors receive the retained scaled graph. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary

structure RetainedOwnerCompanion {H : PosGraph} {T : SpanningTree H.toMultigraph} {b : ℕ}
    (data : OwnerConstructionData H T b) (cert : RouteCertificate (projectedPivotGraph data.decomp)) where
  vertices : AuxVertexPacking data.decomp
  auxiliaryRadii : AuxiliaryCompanionRadii data.decomp cert 7

/-- The equality transports indices and radius certificates. This stage reads
original input weights, never the scaled graph's reference weight formula. -/
noncomputable def buildRetainedOwnerCompanion (G0 H : PosGraph) (hH : H=scaledPosGraph G0 7)
    {T : SpanningTree H.toMultigraph} {b : ℕ} (data : OwnerConstructionData H T b)
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) : Comp (RetainedOwnerCompanion data cert) := by
  subst H
  let run := buildOwnerCompanionConstruction G0 7 data cert
  exact ⟨⟨run.val.vertices,run.val.auxiliaryRadii⟩,run.trace⟩

noncomputable def retainedScaledOwnerCoordinates (G0 H : PosGraph) (hH : H=scaledPosGraph G0 7)
    {T : SpanningTree H.toMultigraph} (hmst : T.IsMST) {b : ℕ}
    (data : OwnerConstructionData H T b) (cert : RouteCertificate (projectedPivotGraph data.decomp))
    (exponent : ℕ) (hP : cert.P=(2:ℝ)^exponent) : Comp (OwnerCoordinateOutput data.decomp cert) :=
  let D := data.decomp
  Comp.bind (buildRetainedOwnerCompanion G0 H hH data cert) fun companion =>
  Comp.bind (constructAuxiliaryGraph D cert data.pivotFlags data.pivotFlags_spec
    data.originalTreeEdges data.originalTreeEdges_spec exponent hP) fun aux =>
  Comp.bind (buildAuxiliaryRootRadii D cert companion.vertices) fun radii =>
  Comp.bind (buildAuxiliaryTreeMembership D cert aux.graph.original aux.graph.original_eq
    data.originalTreeEdges data.originalTreeEdges_spec) fun flags =>
  Comp.bind (buildAuxTreeEdgeList D cert flags) fun treeEdges =>
  Comp.bind (buildStoredRootedTree (auxMST D cert) (auxRoot D cert) treeEdges.val
    treeEdges.property.1 treeEdges.property.2) fun rooted =>
  Comp.bind (buildStoredPhysicalOwnerPreprocessing aux.graph hmst radii.val.2 radii.val.1
    companion.auxiliaryRadii.rawr companion.auxiliaryRadii.rawR radii.property.2 radii.property.1
    (fun v =>by rw [←companion.auxiliaryRadii.lower_scaled v];norm_num)
    (fun v =>by rw [←companion.auxiliaryRadii.upper_scaled v];norm_num)
    flags.val flags.property rooted.val.depth
    (fun v =>by rw [rooted.property];rfl) rooted.val.parent
    (by rw [rooted.property];rfl)) fun prep =>
  Comp.bind (castTreeQueries (congrArg forestOfRootedTree rooted.property)
    (buildTreeQueries (forestOfRootedTree rooted.val))) fun treeIndex =>
  Comp.bind (buildAuxProjectionArray D cert companion.vertices) fun projection =>
    withAuxTables D cert aux.tables
      (computeOwnerCoordinatesFromRuntime prep hmst aux.graph.source aux.graph.target aux.graph.weight
        aux.graph.source_eq aux.graph.target_eq aux.graph.weight_eq treeIndex projection.val projection.property)

 theorem retainedScaledOwnerCoordinates_reference (G0 : PosGraph)
    {T : SpanningTree (scaledPosGraph G0 7).toMultigraph} (hmst : T.IsMST) {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G0 7) T b)
    (cert : RouteCertificate (projectedPivotGraph data.decomp)) (exponent : ℕ)
    (hP : cert.P=(2:ℝ)^exponent) :
    retainedScaledOwnerCoordinates G0 (scaledPosGraph G0 7) rfl hmst data cert exponent hP=
      ownerCoordinateProviderWithTables G0 hmst data cert exponent hP := rfl
end SSSP.Outer
