import SSSP.Outer.ScalesAndSubstitution
import SSSP.Outer.CoordinatePruning
import SSSP.Auxiliary.OwnerActualWidthRows
import SSSP.Auxiliary.OwnerRuntimePreparation

/-! Public composition consuming the computed owner coordinates and the auxiliary edge
tables returned by the coordinate computation, together with the stored owner tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation SSSP.Auxiliary
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Returned output of an owner-coordinate computation: the auxiliary edge tables it built
and the computed owner coordinates `J`. -/
structure OwnerCoordinateOutput (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) where
  tables : AuxEdgeTables D cert
  coordinate : Fin G.n → ℝ
  coordinate_eq : ∀ v, coordinate v = J D cert v

/-- Attach already returned auxiliary edge tables to a coordinate computation (no work). -/
noncomputable def withAuxTables (tables : AuxEdgeTables D cert)
    (coordinates : Comp {coordinate : Fin G.n → ℝ // ∀v,coordinate v=J D cert v}) :
    Comp (OwnerCoordinateOutput D cert) :=
  Comp.bind coordinates fun c => Comp.pure ⟨tables, c.val, c.property⟩

@[simp] theorem withAuxTables_cost (tables : AuxEdgeTables D cert)
    (coordinates : Comp {coordinate : Fin G.n → ℝ // ∀v,coordinate v=J D cert v}) :
    (withAuxTables D cert tables coordinates).cost = coordinates.cost := by
  simp [withAuxTables, Comp.bind_cost', Comp.pure_cost]

/-- Build the outer hierarchy from the returned auxiliary edge tables, the stored owner tree
and the computed owner coordinates (all values of bound traced computations). -/
noncomputable def buildOuterHierarchyWithOwnerCoordinates (tree : StoredOwnerTreeData D)
    (coordinates : Comp (OwnerCoordinateOutput D cert)) :
    Comp (OuterHierarchyResult G) :=
  Comp.bind coordinates fun out =>
    buildOuterHierarchy D cert hmst out.tables tree out.coordinate out.coordinate_eq

theorem buildOuterHierarchyWithOwnerCoordinates_cost (tree : StoredOwnerTreeData D)
    (coordinates : Comp (OwnerCoordinateOutput D cert)) :
    (buildOuterHierarchyWithOwnerCoordinates D cert hmst tree coordinates).cost =
      coordinates.cost + (buildOuterHierarchy D cert hmst coordinates.val.tables tree
        coordinates.val.coordinate coordinates.val.coordinate_eq).cost :=
  Comp.bind_cost' _ _

/-- Use the actual persistent owner scheduler output in the public hierarchy
pipeline. All owner preparation, scheduler, copying and pruning costs remain
in the returned computation. -/
noncomputable def buildOuterHierarchyWithOwnerPreparation
    (tables : AuxEdgeTables D cert) (tree : StoredOwnerTreeData D)
    (prepare : Comp (CertifiedOwnerSchedulerInput D cert hmst))
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (projection_eq : ∀v,projection v=auxProj D v) : Comp (OuterHierarchyResult G) :=
  buildOuterHierarchyWithOwnerCoordinates D cert hmst tree
    (withAuxTables D cert tables (computeOwnerCoordinates D cert hmst prepare projection projection_eq))

/-- Instantiate the public pruning/hierarchy call with the complete owner
index, calendar, endpoint, marker network and activation construction. -/
noncomputable def buildOuterHierarchyWithOwnerRuntime
    (tables : AuxEdgeTables D cert) (tree : StoredOwnerTreeData D)
    (data : PhysicalOwnerPreprocessing (D := D) (cert := cert))
    (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
    (weight : Fin (auxGraph D cert).m → ℝ)
    (hsource : ∀e,source e=(auxGraph D cert).u e)
    (htarget : ∀e,target e=(auxGraph D cert).v e)
    (hweight : ∀e,weight e=(auxGraph D cert).w e)
    (treeIndex : TreeQueryIndex (auxRootedForest D cert))
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (projection_eq : ∀v,projection v=auxProj D v) : Comp (OuterHierarchyResult G) :=
  buildOuterHierarchyWithOwnerCoordinates D cert hmst tree
    (withAuxTables D cert tables (computeOwnerCoordinatesFromRuntime data hmst source target weight
      hsource htarget hweight treeIndex projection projection_eq))

end SSSP.Outer
