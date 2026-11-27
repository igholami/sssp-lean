import SSSP.Primitives.PreparedFixedUniformRange
import SSSP.Model.RejectionPathLaw

/-! The fixed-width sampler is a repeated original-word trial. The geometric
and conditional distributions are erased analysis representations only. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
variable {W h : ℕ}

theorem preparedFixedUniformFin_operationalLaw (range : PreparedFixedUniformRange W h)
    (positive : 0<h) (result : Comp (Fin h)) :
    preparedFixedUniformFin range positive result=
      ∑' k : ℕ,LVComp.TrialPaths.firstHit
        (LVComp.countedTrial (preparedFixedUniformTrial range)) k result :=
  LVComp.TrialPaths.countedRepeatUntil_apply _ _ result

/-- Every original trial uses exactly one fixed-width random word, followed
by its mask, bounds comparison and dispatch. -/
theorem preparedFixedUniformTrial_trace (range : PreparedFixedUniformRange W h)
    (result : Comp (Option (Fin h))) (supported : result∈(preparedFixedUniformTrial range).support) :
    result.trace=[Op.randWord,Op.wordBit,Op.wordCmp,Op.branch] :=by
  unfold preparedFixedUniformTrial LVComp.seq at supported
  obtain ⟨draw,drawSupported,tailSupported⟩:=
    (PMF.mem_support_bind_iff _ _ _).mp supported
  obtain ⟨tail,tailSupported,same⟩:=(LVComp.mem_support_pmfMap_iff _ _ _).mp tailSupported
  dsimp only at tailSupported
  rw [LVComp.ofComp,PMF.mem_support_pure_iff] at tailSupported
  subst tail
  subst result
  unfold uniformMaskedWord at drawSupported
  obtain ⟨raw,_,sameDraw⟩:=(LVComp.mem_support_pmfMap_iff _ _ _).mp drawSupported
  subst draw
  rfl

/-- Each attempt additionally charges invocation, tag comparison and dispatch. -/
theorem preparedFixedUniformAttempt_trace (range : PreparedFixedUniformRange W h)
    (result : Comp (Option (Fin h)))
    (supported : result∈(LVComp.countedTrial (preparedFixedUniformTrial range)).support) :
    result.trace=[Op.call,Op.randWord,Op.wordBit,Op.wordCmp,Op.branch,Op.wordCmp,Op.branch] :=by
  obtain ⟨raw,rawSupported,same⟩:=(LVComp.mem_support_pmfMap_iff _ _ _).mp supported
  subst result
  rw [Comp.rejectionAttempt_trace,preparedFixedUniformTrial_trace range raw rawSupported]
  rfl
end SSSP.Primitives
