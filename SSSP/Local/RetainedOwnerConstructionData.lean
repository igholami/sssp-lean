import SSSP.Local.OwnerConstructionData
import SSSP.Local.RetainedOwnerAssignment
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical
noncomputable def buildRetainedOwnerConstructionData (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b)
 (treeEdges : List (Fin G.m)) (treeNodup : treeEdges.Nodup) (treeSpec : treeEdges.toFinset=T.edges) : Comp (OwnerConstructionData G T b) := by
  let assignment := buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec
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

theorem buildRetainedOwnerConstructionData_decomp (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b)
 (treeEdges : List (Fin G.m)) (treeNodup : treeEdges.Nodup) (treeSpec : treeEdges.toFinset=T.edges) :
    (buildRetainedOwnerConstructionData G T b hb treeEdges treeNodup treeSpec).val.decomp = mkOwnerDecomp G T b hb := by
  unfold buildRetainedOwnerConstructionData
  apply ownerDecompFromTables_eq
  · ext v
    change v ∈ (buildOwnerPivotList (buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec).val.corridors).val.1 ↔
      v ∈ pivotSetA G T b
    exact (buildOwnerPivotList (buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec).val.corridors).val.2.2 v
  · calc
      _ = (buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec).val.cutList.toFinset := by
        ext e
        exact List.mem_toFinset.symm
      _ = _ := (buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec).val.cutList_spec
  · exact (buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec).val.owner_spec


theorem buildRetainedOwnerConstructionData_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b)
 (treeEdges : List (Fin G.m)) (treeNodup : treeEdges.Nodup) (treeSpec : treeEdges.toFinset=T.edges) :
 (buildRetainedOwnerConstructionData G T b hb treeEdges treeNodup treeSpec).cost ≤ 800 * G.n := by
  let assignment := buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec
  let radii := buildOwnerRadiusData assignment.val
  let pivots := buildOwnerPivotList assignment.val.corridors
  have ha := buildRetainedOwnerAssignmentData_cost G T b treeEdges treeNodup treeSpec
  have hr := buildOwnerRadiusData_cost assignment.val
  have hp := collectSeparatorMarks_cost assignment.val.corridors.pivot (List.finRange G.n)
  change pivots.cost ≤ 3 * (List.finRange G.n).length at hp
  simp only [List.length_finRange] at hp
  change assignment.cost ≤ _ at ha
  change radii.cost ≤ _ at hr
  have hn := G.n_pos
  change (assignment.trace ++ radii.trace ++ pivots.trace).length ≤ _
  simp only [List.length_append]
  change assignment.cost + radii.cost + pivots.cost ≤ _
  omega



theorem buildRetainedOwnerConstructionData_pivots (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (b : ℕ) (hb : 1≤b) (treeEdges : List (Fin G.m)) (treeNodup : treeEdges.Nodup)
 (treeSpec : treeEdges.toFinset=T.edges) (v : Fin G.n) :
 v∈(buildRetainedOwnerConstructionData G T b hb treeEdges treeNodup treeSpec).val.pivotVertices ↔
 v∈pivotSetA G T b := by
 change v∈(buildOwnerPivotList (buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec).val.corridors).val.val ↔_
 exact (buildOwnerPivotList (buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec).val.corridors).val.property.2 v

theorem buildRetainedOwnerConstructionData_owner_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
 (b : ℕ) (hb : 1≤b) (treeEdges : List (Fin G.m)) (treeNodup : treeEdges.Nodup)
 (treeSpec : treeEdges.toFinset=T.edges) (v : Fin G.n) :
 (buildRetainedOwnerConstructionData G T b hb treeEdges treeNodup treeSpec).val.assignment.owner v=
 (buildRetainedOwnerConstructionData G T b hb treeEdges treeNodup treeSpec).val.decomp.owner v :=
 congrFun (buildRetainedOwnerConstructionData G T b hb treeEdges treeNodup treeSpec).val.owner_eq v

end SSSP.Local
