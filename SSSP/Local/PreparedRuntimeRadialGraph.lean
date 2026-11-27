import SSSP.Local.StateDenseTables
import SSSP.Local.StateArcEnumerationConstruction
import SSSP.Local.RuntimeBlockConstruction

/-! A concrete state/arc/component preparation pipeline. Its scalar and shell
input arrays remain explicit; no canonical quotient IDs are read at runtime. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure PreparedRuntimeRadialGraph where
  packing : DenseStatePacking P
  physical : Fin packing.arrays.inverse.size → Fin G.n
  physical_eq : ∀i,physical i=P.statePhys (packing.index.symm i)
  arcs : List (StoredArcRecord P)
  arcs_complete : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind
  partition : RuntimeBlockPartition P packing.index

noncomputable def prepareRuntimeRadialGraph (tables : StoredRadialTables P) :
    Comp (PreparedRuntimeRadialGraph P) :=
  let packing := buildDenseStatePacking P tables.coordinate tables.coordinate_eq tables.native tables.native_eq
  let physical := buildDensePhysical P packing.val
  let arcs := enumerateStoredStateArcs P tables
  let partition := buildRuntimeBlockPartition P packing.val.index arcs.val.val arcs.val.property
  ⟨{
    packing := packing.val
    physical := physical.val.val
    physical_eq := physical.val.property
    arcs := arcs.val.val
    arcs_complete := arcs.val.property
    partition := partition.val
  },packing.trace++physical.trace++arcs.trace++partition.trace⟩

end SSSP.Local
