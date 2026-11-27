import SSSP.Outer.StoredNumericPaperPreparation
import SSSP.Outer.StoredNumericPartitionAtoms
import SSSP.Outer.OuterGraftedPartitionCertificate

/-! Erased semantic reference for the numeric event pipeline. Actual part IDs
are retained unchanged. No runtime constructor calls this reference algorithm;
its already checked graph correctness is transported by query equalities. -/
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
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

noncomputable def numericForestPaperParts :
    StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst prelude.paperPreparation.inputs) prep.special.index :=
  (StoredNumericPartData.toActualAtomInput (grid:=prelude) parts).parts.partition

@[simp] theorem numericForestPaperParts_size : (numericForestPaperParts prelude parts).size=parts.components.size := rfl
@[simp] theorem numericForestPaperParts_part : (numericForestPaperParts prelude parts).part=parts.components.part := rfl
@[simp] theorem numericForestPaperParts_representative :
    (numericForestPaperParts prelude parts).representative=parts.components.representative := rfl

 theorem numericForestThreshold_correct (v : Fin prep.special.size) :
    stars.values.threshold v=augTheta D cert hmst (prep.special.index.symm v) := by
  simpa only [Equiv.apply_symm_apply] using stars.values.threshold_eq (prep.special.index.symm v)

noncomputable def numericForestPaperGlobal (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    OuterGlobalClassForest prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts) :=
  (buildOuterGlobalClassForest prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts)
    stars.values.threshold numericForestThreshold_correct cuts hcuts).val

end SSSP.Outer
