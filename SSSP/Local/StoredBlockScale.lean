import SSSP.Local.LocalGeneralGraph
import SSSP.Local.PreparedRuntimeRadialGraph
import SSSP.Local.WindowScaleFormula
import SSSP.Primitives.DependentTable

/-! Read each block's scale from an actual representative and stored shell grid.
Exponentiation and semantic representative selection do not occur at runtime. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

noncomputable def blockGridExponent (z : StateVertex (localRadialParams G T D)) : ℕ :=
  shellWindowExponent (localRadialParams G T D) z

 theorem stateBlockScale_grid_exponent (z : StateVertex (localRadialParams G T D)) :
    stateBlockScale G T D z=(localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys z)*
      ((localRadialParams G T D).K : ℝ)^(blockGridExponent G T D z) :=
  shellWindowScale_exponent (localRadialParams G T D) z

noncomputable def readStoredBlockScale
    (input : PreparedRuntimeRadialGraph (localRadialParams G T D))
    (tables : StoredRadialTables (localRadialParams G T D))
    (shells : StoredNativeShellForest (localRadialParams G T D))
    (hcap : ∀v,(localRadialParams G T D).nativeShell v<(shells.grids (shells.component v)).size)
    (B : Fin input.partition.size) :
    Comp {scale : ℝ //scale=blockScale G T D (input.partition.canonicalEquiv B)} := by
  let run:=readGenericStoredBlockScale (localRadialParams G T D) input.partition.representative tables shells hcap B
  have hstate : (localRadialParams G T D).blockOf (input.partition.representative B)=input.partition.canonicalEquiv B :=by
    have hh:=input.partition.canonicalEquiv_block (input.partition.representative B)
    rw [input.partition.representative_eq] at hh
    exact hh.symm
  have hv : run.val.val=stateBlockScale G T D (input.partition.representative B) :=run.val.property
  exact {
    val:=⟨run.val.val,hv.trans (blockScale_eq_stateBlockScale G T D _ hstate).symm⟩
    trace:=run.trace }

 theorem readStoredBlockScale_cost
    (input : PreparedRuntimeRadialGraph (localRadialParams G T D))
    (tables : StoredRadialTables (localRadialParams G T D))
    (shells : StoredNativeShellForest (localRadialParams G T D))
    (hcap : ∀v,(localRadialParams G T D).nativeShell v<(shells.grids (shells.component v)).size)
    (B : Fin input.partition.size) : (readStoredBlockScale G T D input tables shells hcap B).cost=10 := by
  exact readGenericStoredBlockScale_cost (localRadialParams G T D) input.partition.representative tables shells hcap B

noncomputable def buildStoredBlockScales
    (input : PreparedRuntimeRadialGraph (localRadialParams G T D))
    (tables : StoredRadialTables (localRadialParams G T D))
    (shells : StoredNativeShellForest (localRadialParams G T D))
    (hcap : ∀v,(localRadialParams G T D).nativeShell v<(shells.grids (shells.component v)).size) :
    Comp (∀B : Fin input.partition.size,{scale : ℝ //scale=blockScale G T D (input.partition.canonicalEquiv B)}) :=
  buildDependentTable (readStoredBlockScale G T D input tables shells hcap)

 theorem buildStoredBlockScales_cost
    (input : PreparedRuntimeRadialGraph (localRadialParams G T D))
    (tables : StoredRadialTables (localRadialParams G T D))
    (shells : StoredNativeShellForest (localRadialParams G T D))
    (hcap : ∀v,(localRadialParams G T D).nativeShell v<(shells.grids (shells.component v)).size) :
    (buildStoredBlockScales G T D input tables shells hcap).cost=12*input.partition.size := by
  rw [buildStoredBlockScales,buildDependentTable_cost]
  simp only [readStoredBlockScale_cost,List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul]
  omega

end SSSP.Local
