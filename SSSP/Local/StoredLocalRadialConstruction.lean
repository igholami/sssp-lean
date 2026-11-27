import SSSP.Local.StoredPivotBottleneck
import SSSP.Local.OwnerConstructionData
import SSSP.Local.StoredRadialTableConstruction

/-! Instantiate the compressed-pivot index on retained owner construction data,
then compute every local radial table from its radius and macro arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def buildOwnerStoredBottleneck {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerConstructionData G T b)
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA G T b) (factor : ℕ) :
    Comp (StoredOwnerBottleneck data.decomp factor) :=
  OwnerDecomp.buildStoredPivotBottleneck data.decomp data.assignment.corridors data.pivotVertices
    data.pivotVertices_nodup hpivots data.assignment.owner howner (by
      intro v
      rw [howner]
      exact (data.pivotVertices_mem _).mpr (data.decomp.owner_mem_A v)) factor

theorem constructedOwner_owner_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1≤b) (v : Fin G.n) :
    (buildOwnerConstructionData G T b hb).val.assignment.owner v=
      (buildOwnerConstructionData G T b hb).val.decomp.owner v := rfl

theorem constructedOwner_pivots (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1≤b) (v : Fin G.n) :
    v∈(buildOwnerConstructionData G T b hb).val.pivotVertices ↔v∈pivotSetA G T b := by
  change v∈(buildOwnerPivotList (buildOwnerAssignmentData G T b).val.corridors).val.1 ↔_
  exact (buildOwnerPivotList (buildOwnerAssignmentData G T b).val.corridors).val.2.2 v

noncomputable def buildStoredLocalRadialInput {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (input : StoredOwnerBottleneck data.decomp G.n) :
    Comp (StoredRadialCoordinateInput (localRadialParams G T data.decomp)) :=
  let flags:=buildStoredMacroFlags input
  { val := {
      coordinate :=data.decomp.r
      coordinate_eq :=fun _ =>rfl
      macroFlag :=fun e =>(flags.val e).val
      macro_eq :=fun e =>(flags.val e).property }
    trace :=flags.trace }

@[simp] theorem buildStoredLocalRadialInput_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (input : StoredOwnerBottleneck data.decomp G.n) :
    (buildStoredLocalRadialInput data input).cost≤(20*treeQueryOverhead+17)*(reducedGraph G T).m :=
  buildStoredMacroFlags_cost input

noncomputable def buildOwnerStoredRadialTables {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    Comp (StoredRadialTables (localRadialParams G T data.decomp)) :=
  Comp.bind (buildOwnerStoredBottleneck data howner hpivots G.n) fun index =>
    Comp.bind (buildStoredLocalRadialInput data index) fun input =>
      buildStoredRadialTables (localRadialParams G T data.decomp) input

end SSSP.Local
