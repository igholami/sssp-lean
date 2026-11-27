import SSSP.Local.PreparedRuntimeRadialGraph
import SSSP.Local.RuntimeTreeBlockPreparation
import SSSP.Local.RuntimeThresholdBundle

/-! From explicit scalar/flag/shell inputs to actual packed states, enumerated
arcs, UF blocks, selected block MSTs, and all six computed threshold arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure ComputedRuntimeThresholds where
  prepared : PreparedRuntimeRadialGraph P
  trees : ∀B,RuntimeSelectedTreeBlock P prepared.packing.index prepared.partition prepared.arcs B
  values : LocalPropagationTables P

noncomputable def computePreparedRuntimeThresholds (tables : StoredRadialTables P) :
    Comp (ComputedRuntimeThresholds P) :=
  let prepared := prepareRuntimeRadialGraph P tables
  let inputs := prepareRuntimeTreeBlockInputs P prepared.val.packing.index prepared.val.partition
    prepared.val.arcs prepared.val.arcs_complete
  let bundle := computeRuntimeThresholdBundle P prepared.val.packing.index prepared.val.partition
    prepared.val.physical prepared.val.physical_eq prepared.val.arcs prepared.val.arcs_complete inputs
  ⟨{
    prepared := prepared.val
    trees := bundle.val.1
    values := bundle.val.2
  },prepared.trace++bundle.trace⟩

end SSSP.Local
