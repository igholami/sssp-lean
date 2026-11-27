import SSSP.Routing.RetainedRealRunMergeCost

/-! One bottom-up merge-sort pass over fixed retained columns. Run endpoints
come from actual word additions and returned clamp comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

/-- Inline addition and clamp on loaded word registers. -/
def addClamped (a b limit : ℕ) : Comp {value : ℕ //value=min (a+b) limit} :=by
  let sum:=Comp.emit .wordAdd (a+b)
  let tested:=Comp.emit .wordCmp (decide (sum.val≤limit))
  let branch:=Comp.emit .branch tested.val
  if accepted : branch.val=true then
    have bound : a+b≤limit :=by
      change decide (a+b≤limit)=true at accepted
      exact of_decide_eq_true accepted
    exact ⟨⟨sum.val,(Nat.min_eq_left bound).symm⟩,sum.trace++tested.trace++branch.trace⟩
  else
    have bound : limit≤a+b :=by
      have ne : ¬a+b≤limit :=by
        intro le
        apply accepted
        change decide (a+b≤limit)=true
        exact decide_eq_true le
      omega
    exact ⟨⟨limit,(Nat.min_eq_right bound).symm⟩,sum.trace++tested.trace++branch.trace⟩

@[simp] theorem addClamped_val (a b limit : ℕ) : (addClamped a b limit).val.val=min (a+b) limit :=
  (addClamped a b limit).val.property
@[simp] theorem addClamped_cost (a b limit : ℕ) : (addClamped a b limit).cost=3 :=by
  unfold addClamped
  dsimp only [id]
  split_ifs <;> rfl

noncomputable def mergeRealPass {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (cursor : ℕ) (cursorBound : cursor≤n)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span) :
    Comp {next : RetainedScalarArray capacity (Fin n) n // next.span=target.span} :=by
  let tested:=Comp.emit .wordCmp (decide (cursor=n))
  let branch:=Comp.emit .branch tested.val
  let run : Comp {next : RetainedScalarArray capacity (Fin n) n // next.span=target.span} :=
    if done : branch.val=true then Comp.pure ⟨target,rfl⟩ else by
      have less : cursor<n :=by
        have ne : cursor≠n :=by intro eq;apply done;simp only [branch,tested,Comp.emit_val,eq,decide_true]
        omega
      let mid:=addClamped cursor width n
      let stop:=addClamped mid.val.val width n
      have middle : cursor<mid.val.val ∧mid.val.val≤n :=by rw [addClamped_val];omega
      have endBounds : mid.val.val≤stop.val.val ∧stop.val.val≤n :=by
        have equal:=stop.val.property
        omega
      let merged:=Comp.invoke fun _=>mergeRealRuns source sourceOwned readWeight cursor mid.val.val mid.val.val stop.val.val cursor
        (by omega) le_rfl (by omega) (by omega) (by omega) target targetOwned apart
      let rest:=mergeRealPass source sourceOwned readWeight width positiveWidth stop.val.val endBounds.2 merged.val.val
        (by refine ⟨?_,targetOwned.2⟩;rw [merged.val.property];exact targetOwned.1)
        (by rw [merged.val.property];exact apart)
      exact ⟨⟨rest.val.val,rest.val.property.trans merged.val.property⟩,
        mid.trace++stop.trace++merged.trace++[Op.call]++rest.trace⟩
  exact ⟨run.val,tested.trace++branch.trace++run.trace⟩
termination_by n-cursor
decreasing_by
  have first:=middle.1
  have second:=endBounds.1
  dsimp only [mid,stop] at first second
  omega

end SSSP.Routing
