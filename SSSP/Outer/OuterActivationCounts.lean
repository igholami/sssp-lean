import SSSP.Outer.OuterActivationClasses

/-! Separate arithmetic counts for actual outer activation classification.
The selected B₀ witness costs at most one comparison; the support-window
search costs one addition and one comparison per tested grid entry. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical

theorem selectBaseWitness_arithmeticBound {α : Type} (incoming outgoing : WitnessedMinimum α) :
    Comp.ArithmeticBound (selectBaseWitness incoming outgoing) 0 1 := by
  cases incoming with
  | none => constructor <;> simp [selectBaseWitness, Comp.additionCount, Comp.comparisonCount]
  | some a =>
    cases outgoing with
    | none => constructor <;> simp [selectBaseWitness, Comp.additionCount, Comp.comparisonCount]
    | some c =>
      constructor <;>
        simp only [selectBaseWitness, Comp.additionCount, Comp.comparisonCount,
          Comp.operationCount_bind, Comp.operationCount_emit, Comp.operationCount_realLe,
          Comp.emit_val, Comp.realLe, ↓reduceIte, reduceCtorEq, Nat.zero_add]
      all_goals split <;> simp

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

theorem readOuterStateNameRaw_operationCount (p : OuterGridPreparation D cert hmst)
    (z : AugState D cert hmst) (op : Op) (hread : op ≠ .arrayRead)
    (hbranch : op ≠ .branch) (hwrite : op ≠ .arrayWrite) :
    Comp.operationCount op (readOuterStateNameRaw p z) =
      Comp.operationCount op (selectBaseWitness (p.incoming (augBlockOf D cert hmst z))
        (p.outgoing (augBlockOf D cert hmst z))) := by
  unfold readOuterStateNameRaw
  simp only [Comp.operationCount_bind, Comp.operationCount_emit, hread, hbranch, hwrite,
    ite_false, Nat.zero_add, Comp.emit_val]
  cases hs : (selectBaseWitness (p.incoming (augBlockOf D cert hmst z))
    (p.outgoing (augBlockOf D cert hmst z))).val with
  | none => simp
  | some r =>
    simp only [Comp.operationCount_bind, Comp.operationCount_emit, hread, hbranch, hwrite,
      ite_false, Nat.zero_add, Comp.emit_val]
    cases hp : outerMacroPointer D cert hmst r.2 with
    | none => simp
    | some idx =>
      simp only [Comp.operationCount_bind, Comp.operationCount_emit, hread, hbranch, hwrite,
        ite_false, Nat.zero_add, Comp.emit_val]
      cases hn : p.names idx <;> simp [Comp.operationCount_emit, hread, hwrite]

theorem readOuterStateNameRaw_arithmeticBound (p : OuterGridPreparation D cert hmst)
    (z : AugState D cert hmst) :
    Comp.ArithmeticBound (readOuterStateNameRaw p z) 0 1 := by
  have hs := selectBaseWitness_arithmeticBound
    (p.incoming (augBlockOf D cert hmst z)) (p.outgoing (augBlockOf D cert hmst z))
  constructor
  · rw [Comp.additionCount, readOuterStateNameRaw_operationCount p z .realAdd
      (by decide) (by decide) (by decide)]
    exact hs.additions_le
  · rw [Comp.comparisonCount, readOuterStateNameRaw_operationCount p z .realCompare
      (by decide) (by decide) (by decide)]
    exact hs.comparisons_le

theorem classifyOuterActivation_arithmeticBound (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v)) (v : Fin n) :
    Comp.ArithmeticBound (classifyOuterActivation p index threshold hthreshold v)
      ((27+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))) ((28+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))) := by
  have hn := readOuterStateNameRaw_arithmeticBound p (index.symm v)
  constructor
  · have hname : List.count .realAdd (readOuterStateNameRaw p (index.symm v)).trace ≤ 0 := hn.additions_le
    have hclass : ∀ event : OuterNamedJoinRecord D cert (n := n+G.n) p.support,
        List.count .realAdd (classifyOuterNamedJoinRecord p.support p.ranges event).trace ≤
          (27+32*(Nat.clog 2 (5*outerFExp D cert+3)+1)) :=
      fun event => (classifyOuterNamedJoinRecord_arithmeticBound p.support p.ranges event).additions_le
    unfold classifyOuterActivation
    simp only [Comp.additionCount, Comp.operationCount, List.count_append, Comp.emit,
      List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.zero_add]
    split
    · simp [Comp.pure]
    · simp only [List.count_append, Comp.emit, List.count_cons, List.count_nil,
        beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.zero_add]
      split
      · contradiction
      · simp only [List.count_append, Comp.emit, List.count_cons, List.count_nil,
          beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        calc
          _ ≤ 0+((27+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))) := by
            gcongr <;> first | exact hclass _ | simpa only [Nat.add_zero] using hname
          _ = _ := by omega
  · have hname : List.count .realCompare (readOuterStateNameRaw p (index.symm v)).trace ≤ 1 := hn.comparisons_le
    have hclass : ∀ event : OuterNamedJoinRecord D cert (n := n+G.n) p.support,
        List.count .realCompare (classifyOuterNamedJoinRecord p.support p.ranges event).trace ≤
          (27+32*(Nat.clog 2 (5*outerFExp D cert+3)+1)) :=
      fun event => (classifyOuterNamedJoinRecord_arithmeticBound p.support p.ranges event).comparisons_le
    unfold classifyOuterActivation
    simp only [Comp.comparisonCount, Comp.operationCount, List.count_append, Comp.emit,
      List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.zero_add]
    split
    · simp [Comp.pure]
    · simp only [List.count_append, Comp.emit, List.count_cons, List.count_nil,
        beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.zero_add]
      split
      · contradiction
      · simp only [List.count_append, Comp.emit, List.count_cons, List.count_nil,
          beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        calc
          _ ≤ 1+((27+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))) := by
            gcongr <;> first | exact hclass _ | simpa only [Nat.add_zero] using hname
          _ = _ := by omega

end SSSP.Outer
