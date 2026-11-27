import SSSP.Routing.RetainedPermutationFrame
import SSSP.Routing.RetainedSampleFromPermutation

/-! Complete retained sampler from existing scalar graph/ID columns. The
permutation allocations are threaded into the actual graph descriptor and ID
permissions before record production. Returned records keep their disjoint
storage; no checkpoint is silently restored and no live input is forgotten. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

namespace RetainedPermutationFrame
variable {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}

def extendInput (input : RetainedPivotInput capacity G live)
    (frame : RetainedPermutationFrame n input.arena live) :
    RetainedPivotInput capacity G (frame.secondSpan::frame.firstSpan::live) :=
  input.withInventory frame.after (frame.secondSpan::frame.firstSpan::live)
    (fun span member=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
    frame.bounded frame.disjoint

theorem preserveIDs {m : ℕ} (input : RetainedPivotInput capacity G live)
    (frame : RetainedPermutationFrame n input.arena live)
    (ids : RetainedScalarArray capacity (Fin G.M) m) (permission : ScalarArrayOwnership live ids) :
    ScalarArrayOwnership (frame.secondSpan::frame.firstSpan::live) ids :=
  ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ permission.1),frame.disjoint⟩

end RetainedPermutationFrame

structure RetainedSampleFrame {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    (input : RetainedPivotInput capacity G live)
    (ids : RetainedScalarArray capacity (Fin G.M) n) (permission : ScalarArrayOwnership live ids)
    (k : ℕ) (range : k≤n) where
  permutation : RetainedPermutationFrame n input.arena live
  records : RetainedSampleRecordConstruction G k permutation.after
    (permutation.secondSpan::permutation.firstSpan::live)
  record_eq : ∀i : Fin k,records.columns.record i=
    (readRetainedSampledEdge (permutation.extendInput input) ids
      (permutation.preserveIDs input ids permission) permutation.permutation (Fin.castLE range i)).val

noncomputable def sampleRetainedRecords {W capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (ids : RetainedScalarArray capacity (Fin G.M) n) (permission : ScalarArrayOwnership live ids)
    (k : ℕ) (range : k≤n) (space : input.arena.cursor+6+2*n+4*(3+k)≤capacity)
    (addressFits : capacity<2^W) : LVComp (RetainedSampleFrame input ids permission k range) :=
  LVComp.seq (sampleRetainedPermutationFrame input.arena live input.bounded input.disjoint n
    (by omega) addressFits) fun permutation=>
      let current:=permutation.extendInput input
      have recordSpace : current.arena.cursor+4*(3+k)≤capacity :=by
        have cursor:=permutation.cursor_eq
        change permutation.after.cursor+4*(3+k)≤capacity
        omega
      let records:=buildRetainedSampleFromPermutation current ids (permutation.preserveIDs input ids permission)
        permutation.permutation k range recordSpace
      LVComp.ofComp ⟨{
        permutation:=permutation
        records:=records.val
        record_eq:=by
          intro i
          exact buildRetainedSampleRecordColumns_at G current.arena _ current.bounded current.disjoint k
            recordSpace (fun i=>readRetainedSampledEdge current ids (permutation.preserveIDs input ids permission)
              permutation.permutation (Fin.castLE range i)) i },records.trace⟩

theorem sampleRetainedRecords_expectedCost {W capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (ids : RetainedScalarArray capacity (Fin G.M) n) (permission : ScalarArrayOwnership live ids)
    (k : ℕ) (range : k≤n) (space : input.arena.cursor+6+2*n+4*(3+k)≤capacity)
    (addressFits : capacity<2^W) :
    LVComp.expectedCost (sampleRetainedRecords input ids permission k range space addressFits)≤
      256*(n+k+1:ENNReal) :=by
  unfold sampleRetainedRecords
  apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) (128*(n+1:ENNReal)) (116*(k:ENNReal)+60)
    (fun _ _=>trivial) (sampleRetainedPermutationFrame_expectedCost _ _ _ _ _ _ _) ?_) ?_
  · intro permutation _
    have remainingSpace : (permutation.extendInput input).arena.cursor+4*(3+k)≤capacity :=by
      have cursor:=permutation.cursor_eq
      change permutation.after.cursor+4*(3+k)≤capacity
      omega
    rw [LVComp.ofComp_expectedCost]
    exact_mod_cast buildRetainedSampleFromPermutation_cost (permutation.extendInput input) ids
      (permutation.preserveIDs input ids permission) permutation.permutation k range remainingSpace
  · push_cast
    calc 128*((n:ENNReal)+1)+(116*(k:ENNReal)+60)=128*(n:ENNReal)+116*(k:ENNReal)+188 :=by ring
         _≤256*(n:ENNReal)+256*(k:ENNReal)+256 :=by gcongr <;>norm_num
         _=256*((n:ENNReal)+(k:ENNReal)+1) :=by ring

/-- Erased paper view of the physically retained output. The recomputed
reference below is used exclusively to prove its list/specification fields;
no operational consumer may use this function to materialize storage. -/
noncomputable def RetainedSampleFrame.paperView {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {input : RetainedPivotInput capacity G live}
    {ids : RetainedScalarArray capacity (Fin G.M) n} {permission : ScalarArrayOwnership live ids}
    {k : ℕ} {range : k≤n} (frame : RetainedSampleFrame input ids permission k range) :
    StoredSampleRecords G ids.cells.toList k :=by
  let current:=frame.permutation.extendInput input
  have space : current.arena.cursor+4*(3+k)≤capacity :=by
    change frame.permutation.after.cursor+4*(3+k)≤capacity
    rw [←frame.records.cursor]
    exact frame.records.weight.after.cursor_le
  let reference:=retainedSamplePaperView current ids
    (frame.permutation.preserveIDs input ids permission) frame.permutation.permutation k range space
  have recordsEqual : frame.records.columns.records=reference.records :=by
    unfold RetainedSampleRecordColumns.records
    apply List.map_congr_left
    intro i member
    rw [frame.record_eq]
    exact (buildRetainedSampleRecordColumns_at G current.arena _ current.bounded current.disjoint k space
      (fun i=>readRetainedSampledEdge current ids (frame.permutation.preserveIDs input ids permission)
        frame.permutation.permutation (Fin.castLE range i)) i).symm
  exact { reference with
    records:=frame.records.columns.records
    records_eq:=recordsEqual.trans reference.records_eq }

end SSSP.Routing
