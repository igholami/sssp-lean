import SSSP.Outer.PreparedNumericPartitionAtoms
import SSSP.Outer.StoredNumericForestReference
import SSSP.Outer.StoredNumericStateSemantics

/-! Actual atom IDs/cutoff caches instantiate the paper reference certificate.
All correspondences below are erased; no canonical atom algorithm is executed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalClassForest
  buildOuterGraftedForest buildOuterGlobalEvents buildClassedJoinForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base)
namespace PreparedNumericPartitionAtoms
variable (out : PreparedNumericPartitionAtoms prelude)

 theorem numParts_partData : out.atoms.numParts=out.partData.components.size := by
  rw [PreparedNumericPartitionAtoms.numParts prelude out,out.input_eq]
  rfl

noncomputable def partEquiv : Fin out.atoms.numParts≃Fin out.partData.components.size :=
  finCongr (PreparedNumericPartitionAtoms.numParts_partData prelude out)

 theorem input_part_val (s : Fin prep.special.size) :
    (out.input.input.part s).val=(out.partData.components.part s).val := by
  have h := congrArg (fun input : StoredActualAtomInput prelude.paperCtx prep.radial.state =>
    (input.input.part s).val) out.input_eq
  change (out.input.input.part s).val=(out.partData.input.part s).val at h
  rw [out.partData.part_eq] at h
  exact h

 theorem partEquiv_partOf (s : Fin prep.special.size) :
    PreparedNumericPartitionAtoms.partEquiv prelude out (out.atoms.partOf s)=out.partData.components.part s := by
  have h := congrFun (PreparedNumericPartitionAtoms.partOf_cast prelude out) s
  apply Fin.ext
  exact (congrArg Fin.val h).trans (PreparedNumericPartitionAtoms.input_part_val prelude out s)

 theorem reference_part_correct (s : Fin prep.special.size) :
    PreparedNumericPartitionAtoms.partEquiv prelude out (out.atoms.partOf s)=
      (numericForestPaperParts prelude out.partData).part
        (prep.special.index ((outerStateEquiv D cert hmst).symm (out.input.canonicalState s))) := by
  change PreparedNumericPartitionAtoms.partEquiv prelude out (out.atoms.partOf s)=out.partData.components.part
    (prep.special.index ((outerStateEquiv D cert hmst).symm (outerStateEquiv D cert hmst (prep.special.index.symm s))))
  rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  exact PreparedNumericPartitionAtoms.partEquiv_partOf prelude out s

 theorem scalar_scc_correct (P : ℝ→Prop) (hzero : P 0)
    (down : ∀{a c : ℝ},a≤c → P c → P a) (s t : Fin prep.special.size) :
    StateDirSCC prep.radial.state.graph (fun e =>P (prep.radial.state.graph.len e)) s t ↔
      StateDirSCC (outerStateGraph D cert hmst) (fun e =>P ((outerStateGraph D cert hmst).len e))
        (out.input.canonicalState s) (out.input.canonicalState t) := by
  exact numericOuterState_scc_iff prep P hzero down s t

 theorem cutoff_origin (q : Fin out.atoms.numParts) (hq : out.atoms.isAtom q=true) :
    ∃(B : Fin (outerRadialParams D cert hmst).numBlocks) (x : StateVertex (outerRadialParams D cert hmst)),
      2≤blockSize (outerRadialParams D cert hmst) B ∧ (outerRadialParams D cert hmst).blockOf x=B ∧
      (numericForestPaperParts prelude out.partData).part (prep.special.index (.ord x))=PreparedNumericPartitionAtoms.partEquiv prelude out q ∧
      out.atoms.atomCutoff q hq≤prelude.paperPreparation.inputs.cutoff B := by
  let localPart := Fin.cast (PreparedNumericPartitionAtoms.numParts prelude out) q
  let canonical := out.input.canonicalPart localPart
  have hatom := (out.input.isAtom_iff localPart).mp ((PreparedNumericPartitionAtoms.isAtom_cast prelude out q).mp hq)
  let B := outerAtomBlock D cert hmst prelude.paperCtx canonical hatom
  have blockSpec := outerAtomBlock_spec D cert hmst prelude.paperCtx canonical hatom
  let v := out.input.parts.partition.representative localPart
  have hv : out.input.parts.partition.part v=localPart := out.input.parts.partition.representative_part localPart
  have hvin : out.input.input.part v=localPart := by rw [out.input.part_eq];exact hv
  have hcanonical : outerPartOf D cert hmst prelude.paperCtx (out.input.canonicalState v)=canonical := by
    rw [←out.input.canonicalPart_of_state,hvin]
  obtain ⟨x,hx,hxB⟩ := blockSpec.2.1 _ hcanonical
  have hstate : v=prep.special.index (.ord x) := by
    change (outerStateEquiv D cert hmst).symm ((outerStateEquiv D cert hmst) (prep.special.index.symm v))=.ord x at hx
    rw [Equiv.symm_apply_apply] at hx
    have h := congrArg prep.special.index hx
    simpa only [Equiv.apply_symm_apply] using h
  have hpart : out.partData.components.part v=PreparedNumericPartitionAtoms.partEquiv prelude out q := by
    apply Fin.ext
    exact (PreparedNumericPartitionAtoms.input_part_val prelude out v).symm.trans (congrArg Fin.val hvin)
  refine ⟨B,x,blockSpec.1,hxB,?_,?_⟩
  · rw [numericForestPaperParts_part,←hstate]
    exact hpart
  · have hc := PreparedNumericPartitionAtoms.cutoff prelude out q hq
    change out.atoms.atomCutoff q hq=prelude.paperCtx.blkCutoff B at hc
    exact hc.le

 theorem reference_partition_certificate (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)
    (hcomplete : ∀e∈D.cutEdges,e∈cuts) :
    let paper := numericForestPaperGlobal prelude out.partData cuts hcuts
    ∀reference : OuterGraftedForest paper,
      PartitionForestCertificate out.atoms reference.expansion.result.forest reference.expansion.result.height
        (fun q =>reference.expansion.result.terminalLeaf (PreparedNumericPartitionAtoms.partEquiv prelude out q)) := by
  exact outerGraftedForest_partition_certificate
    (p:=prelude.paperPreparation) (index:=prep.special.index) (parts:=numericForestPaperParts prelude out.partData)
    stars.values.threshold numericForestThreshold_correct cuts hcuts hcomplete prep.radial.state.graph out.atoms
    out.input.canonicalState (PreparedNumericPartitionAtoms.partEquiv prelude out) (PreparedNumericPartitionAtoms.reference_part_correct prelude out)
    (PreparedNumericPartitionAtoms.scalar_scc_correct prelude out) (PreparedNumericPartitionAtoms.cutoff_origin prelude out)
end PreparedNumericPartitionAtoms
end SSSP.Outer
