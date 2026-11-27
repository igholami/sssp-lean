import SSSP.Outer.StoredNumericInnerReferenceData
import SSSP.Outer.StoredNumericMSTThresholdConnectivity

/-! Numeric block IDs preserve exactly the ordinary paper block partition.
Both selected-MST step relations stay in one retained block. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
 {tables : AuxEdgeTables D cert}
 {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
 {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
 (prelude : StoredNumericGridPreparation columns base)

theorem numericInner_paperBlock_injective : Function.Injective prelude.paperBlock := by
 intro B C he
 have hh := (columns.ordinaryBlock_same_iff (prelude.paperRepresentative B).val (prelude.paperRepresentative C).val).mp he
 exact (prelude.paperRepresentative B).property.symm.trans (hh.trans (prelude.paperRepresentative C).property)

theorem numericInner_ordinary_stateBlock (x : StateVertex (outerRadialParams D cert hmst)) :
 prelude.paperBlock ((outerRadialParams D cert hmst).blockOf x)=stars.blocks.stateBlock (prep.special.index (.ord x)) :=
 (prelude.paperBlock_eq _ x rfl).trans
  (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) x)

theorem numericInnerSelectedStep_stable (P : ℝ→Prop) {u v : Fin prep.special.size}
 (step : numericBlockSelectedStep (stars:=stars) P u v) : stars.blocks.stateBlock u=stars.blocks.stateBlock v := by
 obtain ⟨B,i,j,e,he,hedge,hi,hj,hp⟩ := step
 have hs : stars.blocks.stateBlock ((stars.trees B).data.state i)=B := by
   rw [←stars.source.part_eq]
   exact (stars.trees B).data.state_part i
 have ht : stars.blocks.stateBlock ((stars.trees B).data.state j)=B := by
   rw [←stars.source.part_eq]
   exact (stars.trees B).data.state_part j
 exact ((congrArg stars.blocks.stateBlock hi).symm.trans hs).trans (ht.symm.trans (congrArg stars.blocks.stateBlock hj))

include prelude in
theorem paperInnerSelectedStep_stable (P : ℝ→Prop) {u v : Fin prep.special.size}
 (step : paperBlockSelectedStep (prep:=prep) P u v) : stars.blocks.stateBlock u=stars.blocks.stateBlock v := by
 obtain ⟨x,y,w,hu,hv,hedge,hp⟩ := step
 obtain ⟨edge,ha,hw⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hedge
 have hB : (outerRadialParams D cert hmst).blockOf x=(outerRadialParams D cert hmst).blockOf y :=
   ((outerRadialParams D cert hmst).blockOf_eq_iff x y).mpr (Relation.ReflTransGen.single ⟨edge,ha⟩)
 rw [hu,hv,←numericInner_ordinary_stateBlock prelude x,←numericInner_ordinary_stateBlock prelude y]
 exact congrArg prelude.paperBlock hB
end SSSP.Outer
