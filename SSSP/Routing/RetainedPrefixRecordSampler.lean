import SSSP.Routing.RetainedRecordSampler
import SSSP.Routing.RetainedPrefixSampleRead

/-! Sampling the cached used prefix of a permanent ID buffer. The returned
permutation and record columns occupy the caller's trial workspace. A caller
must copy accepted results into older kept storage before releasing it. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

structure RetainedPrefixSampleFrame {capacity n m : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    (input : RetainedPivotInput capacity G live)
    (ids : RetainedScalarArray capacity (Fin G.M) m) (permission : ScalarArrayOwnership live ids)
    (used : n≤m) (k : ℕ) (range : k≤n) where
  permutation : RetainedPermutationFrame n input.arena live
  records : RetainedSampleRecordConstruction G k permutation.after
    (permutation.secondSpan::permutation.firstSpan::live)
  record_eq : ∀i : Fin k,records.columns.record i=
    (readRetainedPrefixSampledEdge (permutation.extendInput input) ids
      (permutation.preserveIDs input ids permission) used permutation.permutation (Fin.castLE range i)).val

noncomputable def sampleRetainedPrefixRecords {W capacity n m : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (ids : RetainedScalarArray capacity (Fin G.M) m) (permission : ScalarArrayOwnership live ids)
    (used : n≤m) (k : ℕ) (range : k≤n) (space : input.arena.cursor+6+2*n+4*(3+k)≤capacity)
    (addressFits : capacity<2^W) : LVComp (RetainedPrefixSampleFrame input ids permission used k range) :=
  LVComp.seq (sampleRetainedPermutationFrame input.arena live input.bounded input.disjoint n
    (by omega) addressFits) fun permutation=>
      let current:=permutation.extendInput input
      have recordSpace : current.arena.cursor+4*(3+k)≤capacity :=by
        have cursor:=permutation.cursor_eq
        change permutation.after.cursor+4*(3+k)≤capacity
        omega
      let read:=fun i : Fin k=>readRetainedPrefixSampledEdge current ids
        (permutation.preserveIDs input ids permission) used permutation.permutation (Fin.castLE range i)
      let records:=buildRetainedSampleRecordColumns G current.arena _ current.bounded current.disjoint k recordSpace read
      LVComp.ofComp ⟨{
        permutation:=permutation
        records:=records.val
        record_eq:=fun i=>buildRetainedSampleRecordColumns_at G current.arena _ current.bounded current.disjoint k
          recordSpace read i },records.trace⟩

theorem sampleRetainedPrefixRecords_expectedCost {W capacity n m : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (input : RetainedPivotInput capacity G live)
    (ids : RetainedScalarArray capacity (Fin G.M) m) (permission : ScalarArrayOwnership live ids)
    (used : n≤m) (k : ℕ) (range : k≤n) (space : input.arena.cursor+6+2*n+4*(3+k)≤capacity)
    (addressFits : capacity<2^W) :
    LVComp.expectedCost (sampleRetainedPrefixRecords input ids permission used k range space addressFits)≤
      256*(n+k+1:ENNReal) :=by
  unfold sampleRetainedPrefixRecords
  apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) (128*(n+1:ENNReal)) (116*(k:ENNReal)+60)
    (fun _ _=>trivial) (sampleRetainedPermutationFrame_expectedCost _ _ _ _ _ _ _) ?_) ?_
  · intro permutation _
    have remainingSpace : (permutation.extendInput input).arena.cursor+4*(3+k)≤capacity :=by
      have cursor:=permutation.cursor_eq
      change permutation.after.cursor+4*(3+k)≤capacity
      omega
    rw [LVComp.ofComp_expectedCost]
    exact_mod_cast buildRetainedSampleRecordColumns_cost G (permutation.extendInput input).arena _
      (permutation.extendInput input).bounded (permutation.extendInput input).disjoint k remainingSpace
      (fun i=>readRetainedPrefixSampledEdge (permutation.extendInput input) ids
        (permutation.preserveIDs input ids permission) used permutation.permutation (Fin.castLE range i)) 20
      (fun _=>le_of_eq (readRetainedPrefixSampledEdge_cost _ _ _ _ _ _))
  · push_cast
    calc 128*((n:ENNReal)+1)+(116*(k:ENNReal)+60)=128*(n:ENNReal)+116*(k:ENNReal)+188 :=by ring
         _≤256*(n:ENNReal)+256*(k:ENNReal)+256 :=by gcongr <;>norm_num
         _=256*((n:ENNReal)+(k:ENNReal)+1) :=by ring

end SSSP.Routing
