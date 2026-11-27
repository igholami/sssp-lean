import SSSP.Local.StoredRadialTableConstruction
import SSSP.Local.StoredShellCapacity

/-! Retain the already computed geometric shell grids for later support reads.
The same scalar/native preparation is run once, with the same trace. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure StoredRadialTableCache where
  tables : StoredRadialTables P
  shells : StoredNativeShellForest P
  capacity : ∀v,P.nativeShell v<(shells.grids (shells.component v)).size

noncomputable def buildStoredRadialTableCache (input : StoredRadialCoordinateInput P) :
    Comp (StoredRadialTableCache P) :=
  let scalars := buildStoredRadialScalars P input
  let components := buildStoredNearComponents P input scalars.val
  let near := buildStoredNearForest P components.val
  let shells := buildStoredShellForest P components.val near.val
  let native := buildStoredNativeShells P input shells.val
  { val :=
      { tables := radialTablesFromStoredScalars P input scalars.val native.val.val native.val.property
        shells := shells.val
        capacity := buildStoredShellForest_native_capacity P components.val near.val }
    trace := scalars.trace++components.trace++near.trace++shells.trace++native.trace }

theorem buildStoredRadialTableCache_tables (input : StoredRadialCoordinateInput P) :
    (buildStoredRadialTableCache P input).val.tables=(buildStoredRadialTables P input).val := rfl

theorem buildStoredRadialTableCache_cost_eq (input : StoredRadialCoordinateInput P) :
    (buildStoredRadialTableCache P input).cost=(buildStoredRadialTables P input).cost := rfl

theorem buildStoredRadialTableCache_cost (input : StoredRadialCoordinateInput P) :
    ((buildStoredRadialTableCache P input).cost : ℝ)≤
      (40*(P.logK : ℝ)+200)*(G.n : ℝ)+200*(G.m : ℝ)+120*(G.n : ℝ)*tau G.n+10 := by
  rw [buildStoredRadialTableCache_cost_eq]
  exact buildStoredRadialTables_cost P input

end SSSP.Local
