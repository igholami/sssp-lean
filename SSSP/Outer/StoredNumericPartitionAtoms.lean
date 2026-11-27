import SSSP.Outer.StoredNumericPartSemantics
import SSSP.Outer.StoredNumericAtomProvider

/-! End-to-end actual numeric parts and atom metadata. The UF part table,
materialized rows, packed vertex IDs and actual atom MSTs are all retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (grid : StoredNumericGridPreparation columns base)

noncomputable def StoredNumericPartData.toActualAtomInput (out : StoredNumericPartData grid) :
    StoredActualAtomInput grid.paperCtx prep.radial.state := by
  let partition : StoredOuterPartPartition grid.paperCtx prep.special.index := {
    size := out.components.size
    part := out.components.part
    representative := out.components.representative
    representative_part := out.components.representative_part
    same_iff := fun u v =>StoredNumericPartData.same_iff (grid:=grid) (out:=out) u v
    size_le := out.components.size_le }
  let parts : StoredOuterParts grid.paperCtx prep.radial.state.network := {
    partition := partition
    records := out.records
    vertices_mem := by
      intro p v
      change v∈out.records.vertices p ↔ out.components.part v=p
      rw [←out.vertices_eq,←out.part_eq]
      exact out.input.vertices_mem p v
    arcs_mem := by
      intro p e
      change e∈out.records.arcs p ↔ out.components.part (prep.radial.state.graph.src e)=p ∧
        out.components.part (prep.radial.state.graph.dst e)=p ∧ prep.radial.state.graph.src e≠prep.radial.state.graph.dst e
      rw [←out.arcs_eq,←out.part_eq]
      exact ⟨out.input.arcs_sound p e,fun he =>out.complete p e he.1 he.2.1 he.2.2⟩ }
  exact {
    parts := parts
    blocks := stars.blocks
    partBlock := out.partBlock
    partBlock_eq := out.partBlock_eq
    input := out.input
    part_eq := out.part_eq
    vertices_eq := out.vertices_eq
    arcs_eq := out.arcs_eq
    complete := out.complete
    arcs_nodup := out.arcs_nodup }

noncomputable def buildStoredNumericActualAtomInput : Comp (StoredActualAtomInput grid.paperCtx prep.radial.state) :=
  Comp.map (fun data =>StoredNumericPartData.toActualAtomInput (grid:=grid) data) (buildStoredNumericPartData grid)

@[simp] theorem buildStoredNumericActualAtomInput_blocks :
    (buildStoredNumericActualAtomInput grid).val.blocks=stars.blocks := rfl
@[simp] theorem buildStoredNumericActualAtomInput_part :
    (buildStoredNumericActualAtomInput grid).val.input.part=(buildStoredNumericPartData grid).val.components.part := by
  exact (buildStoredNumericPartData grid).val.part_eq
@[simp] theorem buildStoredNumericActualAtomInput_size :
    (buildStoredNumericActualAtomInput grid).val.parts.partition.size=(buildStoredNumericPartData grid).val.components.size := rfl

 theorem buildStoredNumericActualAtomInput_cost :
    ((buildStoredNumericActualAtomInput grid).cost : ℝ)≤
      230*((prep.radial.state.graph.M : ℝ)+(prep.special.size : ℝ)*tau prep.special.size) :=
  buildStoredNumericPartData_cost grid

noncomputable def buildStoredNumericPartitionAtoms : Comp (PartitionAtomData prep.radial.state.graph) :=
  Comp.bindWith (buildStoredNumericActualAtomInput grid) fun input equality =>
    buildStoredNumericAtomProvider grid input (by rw [equality];exact buildStoredNumericActualAtomInput_blocks grid)

 theorem buildStoredNumericPartitionAtoms_cost :
    ((buildStoredNumericPartitionAtoms grid).cost : ℝ)≤
      2340*((prep.radial.state.graph.M : ℝ)+(prep.special.size : ℝ)*tau prep.special.size) := by
  have hi := buildStoredNumericActualAtomInput_cost grid
  have hp := buildStoredNumericAtomProvider_cost grid (buildStoredNumericActualAtomInput grid).val
    (buildStoredNumericActualAtomInput_blocks grid)
  rw [buildStoredNumericPartitionAtoms,Comp.bindWith_cost,Nat.cast_add]
  change ((buildStoredNumericActualAtomInput grid).cost : ℝ)+
    ((buildStoredNumericAtomProvider grid (buildStoredNumericActualAtomInput grid).val
      (buildStoredNumericActualAtomInput_blocks grid)).cost : ℝ)≤_
  change ((buildStoredNumericAtomProvider grid (buildStoredNumericActualAtomInput grid).val
    (buildStoredNumericActualAtomInput_blocks grid)).cost : ℝ)≤
      2110*((prep.radial.state.graph.M : ℝ)+(prep.special.size : ℝ)*tau prep.special.size) at hp
  nlinarith

@[simp] theorem buildStoredNumericPartitionAtoms_numParts :
    (buildStoredNumericPartitionAtoms grid).val.numParts=(buildStoredNumericPartData grid).val.components.size := rfl
@[simp] theorem buildStoredNumericPartitionAtoms_partOf :
    (buildStoredNumericPartitionAtoms grid).val.partOf=(buildStoredNumericPartData grid).val.components.part :=
  (buildStoredNumericPartData grid).val.part_eq

 theorem buildStoredNumericPartitionAtoms_same (u v : Fin prep.special.size) :
    (buildStoredNumericPartitionAtoms grid).val.partOf u=(buildStoredNumericPartitionAtoms grid).val.partOf v ↔
      SameOuterPart D cert hmst grid.paperCtx (outerStateEquiv D cert hmst (prep.special.index.symm u))
        (outerStateEquiv D cert hmst (prep.special.index.symm v)) := by
  rw [buildStoredNumericPartitionAtoms_partOf]
  exact StoredNumericPartData.same_iff (grid:=grid) (out:=(buildStoredNumericPartData grid).val) u v
end SSSP.Outer
