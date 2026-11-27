import SSSP.Outer.StoredNumericAlignedClasses
import SSSP.Outer.StoredNumericInnerStreams
import SSSP.Outer.StoredNumericGlobalTerminalCost

/-! Executed numeric event counts and block costs follow selected-MST list
cardinalities. There is no supplied event budget. -/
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

 theorem buildStoredNumericAlignedBlock_length (B : Fin stars.blocks.size) :
    (buildStoredNumericAlignedBlock prelude parts B).val.length≤(stars.trees B).selection.selected.length := by
  have h := congrArg List.length (buildStoredNumericAlignedBlock_originals prelude parts B)
  rw [List.length_map] at h
  cases hal : prelude.alignment.alignment.aligned B
  · simp only [hal,Bool.false_eq_true,ite_false,List.length_nil] at h
    omega
  · simp only [hal,ite_true,List.length_map] at h
    rw [h]
    exact readStoredNumericSignificantEdges_length prelude parts B _ _

 theorem buildStoredNumericAlignedClasses_length (blocks : List (Fin stars.blocks.size)) :
    (buildStoredNumericAlignedClasses prelude parts blocks).val.length≤
      (blocks.map (fun B =>(stars.trees B).selection.selected.length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    have hb := buildStoredNumericAlignedBlock_length prelude parts B
    simp only [buildStoredNumericAlignedClasses,Comp.bind_val',appendClassifiedEvents_val,List.length_append,List.map_cons,List.sum_cons]
    omega

 theorem buildStoredNumericAlignedClasses_cost (blocks : List (Fin stars.blocks.size)) :
    (buildStoredNumericAlignedClasses prelude parts blocks).cost≤3*blocks.length+
      (63+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*
        (blocks.map (fun B =>(stars.trees B).selection.selected.length)).sum := by
  induction blocks with
  | nil => simp only [buildStoredNumericAlignedClasses,Comp.pure_cost,List.length_nil,List.map_nil,List.sum_nil];omega
  | cons B rest ih =>
    have hb := buildStoredNumericAlignedBlock_cost prelude parts B
    have hl := buildStoredNumericAlignedBlock_length prelude parts B
    simp only [buildStoredNumericAlignedClasses,Comp.bind_cost',appendClassifiedEvents_cost,List.length_cons,List.map_cons,List.sum_cons]
    nlinarith

 theorem buildNumericInnerBlock_length (B : Fin stars.blocks.size) :
    (buildNumericInnerBlock prelude parts B).val.length≤(stars.trees B).selection.selected.length := by
  unfold buildNumericInnerBlock
  simp only [Comp.emit_val]
  split
  · rename_i take
    have hns : 2≤columns.counts B.castSucc := of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
    let sources := readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)
    have hp := (orderNumericInnerBlock B hns sources.val).val.originals_perm.length_eq
    simp only [List.length_map] at hp
    have hl := readStoredNumericSignificantEdges_length prelude parts B (stars.trees B).selection.selected (fun _ h =>h)
    simp only [Comp.emit_val,Comp.bind_val',Comp.map_val]
    change (orderNumericInnerBlock B hns sources.val).val.events.length≤_
    exact hp.le.trans hl
  · simp only [Comp.pure_val,List.length_nil];omega

 theorem buildNumericInnerBlock_cost (B : Fin stars.blocks.size) :
    (buildNumericInnerBlock prelude parts B).cost≤
      9+(243+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*(stars.trees B).selection.selected.length := by
  unfold buildNumericInnerBlock
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · rename_i take
    have hns : 2≤columns.counts B.castSucc := of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
    let sources := readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)
    have hc := readStoredNumericSignificantEdges_cost prelude parts B (stars.trees B).selection.selected (fun _ h =>h)
    have hl := readStoredNumericSignificantEdges_length prelude parts B (stars.trees B).selection.selected (fun _ h =>h)
    have ho := orderNumericInnerBlock_cost B hns sources.val
    simp only [List.length_append,List.length_cons,List.length_nil]
    change 1+1+1+1+1+(1+(Comp.bind sources (fun records =>Comp.map NumericInnerBlockOrder.events (orderNumericInnerBlock B hns records))).cost)≤_
    rw [Comp.bind_cost']
    change 1+1+1+1+1+(1+(sources.cost+(orderNumericInnerBlock B hns sources.val).cost))≤_
    change sources.cost≤_ at hc
    change sources.val.length≤_ at hl
    nlinarith
  · change 1+1+1+1+1+0≤_
    omega

end SSSP.Outer
