import SSSP.Routing.SamplePrimitives
import SSSP.Primitives.WordMultiply

/-! Counted integer parameters shared by sampled-band and scale preparation. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def buildStoredTExponent (t : ℕ) : Comp {value : ℕ //value=Nat.clog 2 (4*t)} :=
  let input := Comp.emit .wordShift (t <<< 2)
  let run := wordClog input.val
  ⟨⟨run.val,by simp only [run,wordClog_correct,input,Comp.emit_val,Nat.shiftLeft_eq]; congr 1; omega⟩,
    input.trace++run.trace⟩

theorem buildStoredTExponent_cost (t : ℕ) :
    (buildStoredTExponent t).cost ≤ 8*Nat.clog 2 (4*t)+5 := by
  unfold buildStoredTExponent
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_singleton]
  change 1+(wordClog (t <<< 2)).cost≤_
  have h :=wordClog_cost (t <<< 2)
  have he : t <<< 2=4*t :=by rw [Nat.shiftLeft_eq];omega
  rw [he] at h ⊢
  omega

@[simp] theorem buildStoredTExponent_val (t : ℕ) :
    (buildStoredTExponent t).val.val=Nat.clog 2 (4*t) :=
  (buildStoredTExponent t).val.property

structure StoredSamplingParameters (t : ℕ) where
  tExponent : ℕ
  tExponent_eq : tExponent=Nat.clog 2 (4*t)
  windowExponent : ℕ
  windowExponent_eq : windowExponent=2*Nat.clog 2 (4*t)
  scaleExponent : ℕ
  scaleExponent_eq : scaleExponent=Nat.clog 2 ((16*t)^5)
  scaleRange : ℕ
  scaleRange_eq : scaleRange=HParam t
  lastScale : ℕ
  lastScale_eq : lastScale=ellParam t

noncomputable def buildStoredSamplingParameters (t : ℕ) : Comp (StoredSamplingParameters t) :=
  let te :=buildStoredTExponent t
  let we :=Comp.emit .wordAdd (te.val.val+te.val.val)
  let T :=Comp.emit .wordShift ((1:ℕ) <<< te.val.val)
  let q :=Comp.emit .wordShift (t <<< 4)
  let square :=wordMultiply q.val q.val
  let fourth :=wordMultiply square.val square.val
  let fifth :=wordMultiply fourth.val q.val
  let he :=wordClog fifth.val
  let H :=Comp.emit .wordShift ((1:ℕ) <<< he.val)
  let tT :=wordMultiply t T.val
  let tTT :=wordMultiply tT.val T.val
  let ell :=wordClog tTT.val
  have hT : T.val=TParam t :=by
    simp only [T,Comp.emit_val,Nat.shiftLeft_eq,Nat.one_mul,te.val.property,TParam]
  have hq : q.val=16*t :=by change t <<< 4=_;rw [Nat.shiftLeft_eq];omega
  have hh : fifth.val=(16*t)^5 :=by
    simp only [fifth,fourth,square,wordMultiply_val,hq]
    ring
  have heq : he.val=Nat.clog 2 ((16*t)^5) :=by rw [wordClog_correct,hh]
  have hell : ell.val=ellParam t :=by
    simp only [ell,wordClog_correct,tTT,tT,wordMultiply_val,hT,ellParam]
    congr 1
    ring
  let output : StoredSamplingParameters t := {
    tExponent :=te.val.val
    tExponent_eq :=te.val.property
    windowExponent :=we.val
    windowExponent_eq :=by simp only [we,Comp.emit_val,te.val.property];omega
    scaleExponent :=he.val
    scaleExponent_eq :=heq
    scaleRange :=H.val
    scaleRange_eq :=by simp only [H,Comp.emit_val,Nat.shiftLeft_eq,Nat.one_mul,heq,HParam]
    lastScale :=ell.val
    lastScale_eq :=hell }
  ⟨output,te.trace++we.trace++T.trace++q.trace++square.trace++fourth.trace++fifth.trace++
    he.trace++H.trace++tT.trace++tTT.trace++ell.trace⟩

end SSSP.Routing
