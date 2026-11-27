import SSSP.Local.OwnerConstruction
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

/-- Owner construction retains its actual forest edge list for subsequent
auxiliary preprocessing. -/
structure OwnerConstructionData (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) where
  decomp : OwnerDecomp G T b
  assignment : OwnerAssignmentData G T b
  owner_eq : assignment.owner = decomp.owner
  radii_eq : ∀ v, decomp.R v = (buildOwnerRadiusData assignment).val.R v ∧
    decomp.r v = (buildOwnerRadiusData assignment).val.r v
  pivotVertices : List (Fin G.n)
  pivotVertices_nodup : pivotVertices.Nodup
  pivotVertices_mem : ∀ v, v ∈ pivotVertices ↔ v ∈ decomp.A
  pivotFlags : Fin G.n → Bool
  pivotFlags_spec : ∀ v, pivotFlags v = true ↔ v ∈ decomp.A
  originalTreeEdges : List (Fin G.m)
  originalTreeEdges_nodup : originalTreeEdges.Nodup
  originalTreeEdges_spec : originalTreeEdges.toFinset = T.edges \ decomp.cutEdges

noncomputable def buildOwnerConstructionData (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b) : Comp (OwnerConstructionData G T b) := by
  let assignment := buildOwnerAssignmentData G T b
  let radii := buildOwnerRadiusData assignment.val
  let pivots := buildOwnerPivotList assignment.val.corridors
  let actualA : Finset (Fin G.n) := ⟨(pivots.val.1 : Multiset (Fin G.n)),pivots.val.2.1⟩
  let actualCuts : Finset (Fin G.m) :=
    ⟨(assignment.val.cutList : Multiset (Fin G.m)),assignment.val.cutList_nodup⟩
  have hA : actualA = pivotSetA G T b := by
    ext v
    change v ∈ pivots.val.1 ↔ v ∈ pivotSetA G T b
    exact pivots.val.2.2 v
  have hcuts : actualCuts = cutEdgeSet G T (pivotSetA G T b) := by
    have heq : actualCuts = assignment.val.cutList.toFinset := by
      ext e
      exact List.mem_toFinset.symm
    exact heq.trans assignment.val.cutList_spec
  let D := ownerDecompFromTables G T b hb actualA hA actualCuts hcuts assignment.val.owner
    assignment.val.owner_spec radii.val.R radii.val.r radii.val.R_spec radii.val.r_spec
  have hretained : assignment.val.retained.toFinset = T.edges \ D.cutEdges := by
    rw [assignment.val.retained_spec]
    change ownerEdgeSet G T (pivotSetA G T b) = T.edges \ actualCuts
    rw [hcuts]
    rfl
  exact { val := { decomp := D
                   assignment := assignment.val
                   owner_eq := rfl
                   radii_eq := fun _ => ⟨rfl,rfl⟩
                   pivotVertices := pivots.val.1
                   pivotVertices_nodup := pivots.val.2.1
                   pivotVertices_mem := by
                     intro v
                     change v ∈ pivots.val.1 ↔ v ∈ actualA
                     rfl
                   pivotFlags := assignment.val.corridors.pivot
                   pivotFlags_spec := by
                     intro v
                     change assignment.val.corridors.pivot v = true ↔ v ∈ actualA
                     rw [hA]
                     exact assignment.val.corridors.pivot_spec v
                   originalTreeEdges := assignment.val.retained
                   originalTreeEdges_nodup := assignment.val.retained_nodup
                   originalTreeEdges_spec := hretained }
          trace := assignment.trace ++ radii.trace ++ pivots.trace }

@[simp] theorem buildOwnerConstructionData_decomp (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) (hb : 1 ≤ b) :
    (buildOwnerConstructionData G T b hb).val.decomp = (buildOwnerDecomp G T b hb).val := rfl

@[simp] theorem buildOwnerConstructionData_cost_eq (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) (hb : 1 ≤ b) :
    (buildOwnerConstructionData G T b hb).cost = (buildOwnerDecomp G T b hb).cost := rfl

theorem buildOwnerConstructionData_cost (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) (hb : 1 ≤ b) :
    (buildOwnerConstructionData G T b hb).cost ≤ 800 * G.n := by
  rw [buildOwnerConstructionData_cost_eq]
  exact buildOwnerDecomp_cost G T b hb
end SSSP.Local
