import SSSP.Routing.RetainedRoutingThresholdScan
import SSSP.Routing.RetainedRoutingBandRecordRows
import SSSP.Routing.StoredSampleWindows

/-! The list suffix below is an erased view of the indexed scan's returned
cursor. No list construction or semantic weight lookup executes in that scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model

 theorem routingBelowCursorReference_bounds {n : ℕ} (readWeight : Fin n→Comp ℝ)
    (exponent : ℕ) (lower : ℝ) (fuel cursor : ℕ) (bounds : cursor+fuel≤n) :
    cursor≤routingBelowCursorReference readWeight exponent lower fuel cursor bounds ∧
      routingBelowCursorReference readWeight exponent lower fuel cursor bounds≤cursor+fuel :=by
  simpa only [runRoutingBelowCursor_val] using
    runRoutingBelowCursor_bounds readWeight exponent lower fuel cursor bounds

 theorem routingBelowCursorReference_records {G : PivotGraph} {n : ℕ}
    (readWeight : Fin n→Comp ℝ) (readRecord : Fin n→Comp (SampledEdgeRecord G))
    (weights : ∀i,(readWeight i).val=(readRecord i).val.weight)
    (exponent : ℕ) (lower : ℝ) (fuel cursor : ℕ) (bounds : cursor+fuel≤n) :
    let last:=routingBelowCursorReference readWeight exponent lower fuel cursor bounds
    (dropStoredBelow G exponent lower (routingBandRecordRows readRecord fuel cursor bounds)).val=
      routingBandRecordRows readRecord (cursor+fuel-last) last (by
        have h:=routingBelowCursorReference_bounds readWeight exponent lower fuel cursor bounds
        omega) :=by
  dsimp only
  induction fuel generalizing cursor with
  | zero =>simp [routingBandRecordRows,routingBelowCursorReference,dropStoredBelow,Comp.pure_val]
  | succ fuel ih =>
    rw [routingBandRecordRows,dropStoredBelow]
    simp only [routingBelowCursorReference]
    simp only [Comp.bind_val',Comp.emit_val,Comp.doubleReal_val,Comp.realLt]
    have same:=weights ⟨cursor,by omega⟩
    by_cases below : (2:ℝ)^exponent*(readWeight ⟨cursor,by omega⟩).val<lower
    · rw [←same]
      simp only [Comp.emit_val,below,decide_true,↓reduceIte]
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (cursor+1) (by omega)
    · rw [←same]
      simp only [Comp.emit_val,below,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_val,
        Nat.add_sub_cancel_left]
      rfl

 theorem runRoutingBelowCursor_records {G : PivotGraph} {n : ℕ}
    (readWeight : Fin n→Comp ℝ) (readRecord : Fin n→Comp (SampledEdgeRecord G))
    (weights : ∀i,(readWeight i).val=(readRecord i).val.weight)
    (exponent : ℕ) (lower : ℝ) (fuel cursor : ℕ) (bounds : cursor+fuel≤n) :
    let last:=(runRoutingBelowCursor readWeight exponent lower fuel cursor bounds).val
    (dropStoredBelow G exponent lower (routingBandRecordRows readRecord fuel cursor bounds)).val=
      routingBandRecordRows readRecord (cursor+fuel-last) last (by
        have h:=runRoutingBelowCursor_bounds readWeight exponent lower fuel cursor bounds
        omega) :=by
  dsimp only
  simpa only [runRoutingBelowCursor_val] using
    routingBelowCursorReference_records readWeight readRecord weights exponent lower fuel cursor bounds

end SSSP.Routing
