import SSSP.Primitives.RetainedTraversalPredicates
import SSSP.Model.RegisterPrimitives

/-! Tight-edge testing on the original graph. Scaled signed distances remain
pairs throughout; the edge is scaled by seven actual doubling steps. No
runtime multiplication, division or signed-pair denotation is evaluated. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

@[inline] noncomputable def signedEqual (left right : Comp.SignedReal) : Comp Bool :=
  Comp.bind (Comp.signedLe left right) fun forward=>
    Comp.bind (Comp.signedLe right left) fun backward=>
      Comp.emit .wordBit (forward && backward)

 theorem signedEqual_cost (left right : Comp.SignedReal) : (signedEqual left right).cost=7 :=by
  simp only [signedEqual,Comp.bind_cost',Comp.signedLe_cost,Comp.emit_cost]

 theorem signedEqual_val (left right : Comp.SignedReal) :
    (signedEqual left right).val=true ↔ left.val=right.val :=by
  simp only [signedEqual,Comp.bind_val',Comp.emit_val,Bool.and_eq_true,Comp.signedLe_val]
  exact le_antisymm_iff.symm

noncomputable def traversalScaledTightEdge {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (readLabel : Fin G.n→Comp (Option Comp.SignedReal))
    (source target : Fin G.n) (edge : Fin G.m) : Comp Bool :=
  Comp.bind (Comp.invoke fun _=>readLabel source) fun sourceLabel=>
  Comp.bind (Comp.branchValue sourceLabel) fun sourceValue=>
    match sourceValue with
    | none=>Comp.wordEq 0 1
    | some leftPair=>
      Comp.bind (Comp.invoke fun _=>readLabel target) fun targetLabel=>
      Comp.bind (Comp.branchValue targetLabel) fun targetValue=>
        match targetValue with
        | none=>Comp.wordEq 0 1
        | some rightPair=>
          Comp.bind (input.readWeight edge) fun weight=>
          Comp.bind (Comp.doubleReal 7 weight) fun scaled=>
          Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero=>
          Comp.bind (Comp.signedAdd leftPair (scaled,zero)) fun candidate=>signedEqual candidate rightPair

 theorem traversalScaledTightEdge_cost {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (readLabel : Fin G.n→Comp (Option Comp.SignedReal))
    (source target : Fin G.n) (edge : Fin G.m)
    (B : ℕ) (bound : ∀vertex,(readLabel vertex).cost≤B) :
    (traversalScaledTightEdge input readLabel source target edge).cost≤2*B+55 :=by
  have hs:=bound source
  have ht:=bound target
  unfold traversalScaledTightEdge
  simp only [Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,Comp.branchValue_cost,Comp.branchValue_val]
  split
  · simp only [Comp.wordEq_cost];omega
  · simp only [Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,Comp.branchValue_cost,Comp.branchValue_val]
    split
    · simp only [Comp.wordEq_cost];omega
    · simp only [Comp.bind_cost',ReadonlyGraphInput.readWeight_cost,Comp.doubleReal_cost,
        Comp.emit_cost,Comp.signedAdd_cost,signedEqual_cost]
      omega

 theorem traversalScaledTightEdge_val {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (readLabel : Fin G.n→Comp (Option Comp.SignedReal))
    (source target : Fin G.n) (edge : Fin G.m) :
    (traversalScaledTightEdge input readLabel source target edge).val=true ↔
      ∃leftPair rightPair : Comp.SignedReal,(readLabel source).val=some leftPair ∧
        (readLabel target).val=some rightPair ∧ leftPair.val+128*G.w edge=rightPair.val :=by
  unfold traversalScaledTightEdge
  simp only [Comp.bind_val',Comp.invoke_val,Comp.branchValue_val]
  cases hs : (readLabel source).val with
  | none=>simp [hs,Comp.wordEq_val]
  | some leftPair=>
    cases ht : (readLabel target).val with
    | none=>simp [hs,ht,Comp.wordEq_val]
    | some rightPair=>
      have core : (signedEqual (Comp.signedAdd leftPair
          ((Comp.doubleReal 7 (input.readWeight edge).val).val,0)).val rightPair).val=true ↔
          leftPair.val+128*G.w edge=rightPair.val :=by
        rw [signedEqual_val,Comp.signedAdd_val]
        simp only [Comp.SignedReal.val,Comp.doubleReal_val,ReadonlyGraphInput.readWeight_val,sub_zero]
        norm_num
      simp only [hs,ht,Comp.bind_val',Comp.invoke_val,Comp.branchValue_val,Comp.emit_val,
        Option.some.injEq]
      constructor
      · intro tight
        exact ⟨leftPair,rightPair,rfl,rfl,core.mp tight⟩
      · rintro ⟨leftOther,rightOther,leftEq,rightEq,tight⟩
        cases leftEq
        cases rightEq
        exact core.mpr tight
end SSSP.Primitives
