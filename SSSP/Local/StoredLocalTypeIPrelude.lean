import SSSP.Local.StoredLocalCutoffs
import SSSP.Local.StoredSubthresholdComponents
import SSSP.Local.RuntimeSeparateGrids

/-! Source construction for local type-I components. Actual owner, shell,
threshold, name and alignment computations feed stored block cutoffs; each
returned block MST is then filtered and component-labelled at that cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

structure StoredLocalTypeIData (p : RuntimeNamedSupportPrelude G T data computed) where
  cutoffs : Σmask : RuntimeAlignmentMask p,∀B,StoredLocalCutoff p mask B
  components : ∀B : Fin computed.prepared.partition.size,
    StoredSubthresholdComponents (computed.trees B).block.graph (computed.trees B).selected
      (cutoffs.2 B).value
  separate : ∀B,RuntimeSeparateGrid p B

noncomputable def buildStoredLocalTypeIData (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) : Comp (StoredLocalTypeIData p) :=
  Comp.bind (buildStoredLocalCutoffs p hmst hlarge) fun cutoffs =>
  Comp.bind (buildDependentTable (fun B : Fin computed.prepared.partition.size =>
    buildStoredSubthresholdComponents (computed.trees B).block.graph (computed.trees B).selected
      (cutoffs.2 B).value)) fun components =>
  Comp.bind (buildRuntimeSeparateGrids p cutoffs.1 cutoffs.2) fun separate =>
    Comp.pure ⟨cutoffs,components,separate⟩

structure StoredLocalTypeIPrelude (G : PosGraph) (T : SpanningTree G.toMultigraph) where
  source : StoredLocalNamedSupportResult G T
  localData : StoredLocalTypeIData source.supportData

noncomputable def buildStoredLocalTypeIPrelude (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) : Comp (StoredLocalTypeIPrelude G T) :=
  Comp.bind (buildStoredLocalNamedSupports G T) fun source =>
  Comp.bind (buildStoredLocalTypeIData source.supportData hmst hlarge) fun localData =>
    Comp.pure ⟨source,localData⟩

end SSSP.Local
