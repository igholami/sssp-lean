import SSSP.Outer.OuterGridConstruction

/-! Per-state names follow the attaining macro edge of that state's own B₀.
Block minima are not substituted for individual attachment thresholds. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

noncomputable def readOuterStateNameRaw (p : OuterGridPreparation D cert hmst)
    (z : AugState D cert hmst) : Comp (Option (Fin cert.dict.length × ℝ)) :=
  Comp.bind (Comp.emit .arrayRead (augBlockOf D cert hmst z)) fun C =>
  Comp.bind (Comp.emit .arrayRead (p.incoming C)) fun inc =>
  Comp.bind (Comp.emit .arrayRead (p.outgoing C)) fun out =>
  Comp.bind (selectBaseWitness inc out) fun sel =>
    match sel with
    | none => Comp.pure none
    | some (_, e) =>
      Comp.bind (Comp.emit .arrayRead (outerMacroPointer D cert hmst e)) fun ptr =>
      Comp.bind (Comp.emit .branch ptr) fun ptr =>
        match ptr with
        | none => Comp.pure none
        | some idx =>
          Comp.bind (Comp.emit .arrayRead (p.names idx)) fun a =>
            match a with
            | none => Comp.pure none
            | some a => Comp.emit .arrayWrite (some (idx, a))

theorem readOuterStateNameRaw_cost (p : OuterGridPreparation D cert hmst)
    (z : AugState D cert hmst) : (readOuterStateNameRaw p z).cost ≤ 12 := by
  have hs := selectBaseWitness_cost (p.incoming (augBlockOf D cert hmst z))
    (p.outgoing (augBlockOf D cert hmst z))
  simp only [readOuterStateNameRaw, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  split
  · simp only [Comp.pure_cost]; omega
  · simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
    split
    · simp only [Comp.pure_cost]; omega
    · simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
      split <;> simp only [Comp.pure_cost, Comp.emit_cost] <;> omega

theorem readOuterStateNameRaw_spec (p : OuterGridPreparation D cert hmst)
    (z : AugState D cert hmst) (th : ℝ) (hth : augTheta D cert hmst z = (th : WithTop ℝ)) :
    ∃ idx a, (readOuterStateNameRaw p z).val = some (idx, a) ∧
      p.names idx = some a ∧ 0 < a ∧ a ≤ th ∧ th < outerF D cert * a := by
  let C := augBlockOf D cert hmst z
  let inc := p.incoming C
  let out := p.outgoing C
  have hinc : WitnessedMinimum.value inc = augI_0 D cert hmst z := by
    rw [show inc = (buildOuterIncomingWitnesses D cert hmst).val C from congrFun p.incoming_eq C]
    exact buildOuterIncomingWitnesses_value D cert hmst z
  have hout : WitnessedMinimum.value out = augO_0 D cert hmst z := by
    rw [show out = (buildOuterOutgoingWitnesses D cert hmst).val C from congrFun p.outgoing_eq C]
    exact buildOuterOutgoingWitnesses_value D cert hmst z
  have hb0lt := (outer_bottleneck D cert hmst z).1.mpr
    (show augTheta D cert hmst z < ⊤ by rw [hth]; exact WithTop.coe_lt_top _)
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hb0lt)
  have hselval : WitnessedMinimum.value (selectBaseWitness inc out).val = (b0 : WithTop ℝ) := by
    rw [selectBaseWitness_value, hinc, hout]
    exact hb0.symm
  obtain ⟨⟨w, e⟩, hsel⟩ : ∃ r, (selectBaseWitness inc out).val = some r := by
    cases hs : (selectBaseWitness inc out).val with
    | none => rw [hs] at hselval; exact absurd hselval WithTop.top_ne_coe
    | some r => exact ⟨r, rfl⟩
  have hw : w = b0 := by rw [hsel] at hselval; exact WithTop.coe_injective hselval
  subst b0
  have hor := selectBaseWitness_origin inc out w e hsel
  have hmacro : (outerRadialParams D cert hmst).isMacro e = true ∧
      (outerPrunedGraph D cert hmst).w e = w := by
    rcases hor with hi | ho
    · rw [show inc = (buildOuterIncomingWitnesses D cert hmst).val C from congrFun p.incoming_eq C] at hi
      exact buildOuterIncomingWitnesses_origin D cert hmst C w e hi
    · rw [show out = (buildOuterOutgoingWitnesses D cert hmst).val C from congrFun p.outgoing_eq C] at ho
      exact buildOuterOutgoingWitnesses_origin D cert hmst C w e ho
  let idx := outerMacroDictIdx D cert hmst e hmacro.1
  let a := compressedName D cert hmst idx
  have hused : (macroEdgesWithIdx D cert hmst idx).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmacro.1, rfl⟩⟩
  have hptr : outerMacroPointer D cert hmst e = some idx := by
    unfold outerMacroPointer
    rw [dif_pos hmacro.1]
  have hname : p.names idx = some a := by
    rw [p.names_eq, buildOuterNameTable_eq, if_pos hused]
  have hb := compressedName_bounds_of_base_witness D cert hmst hth hb0.symm e hmacro.1 hmacro.2
  refine ⟨idx, a, ?_, hname, compressedName_pos_of_used D cert hmst idx hused, hb⟩
  unfold readOuterStateNameRaw
  simp only [Comp.bind_val', Comp.emit_val]
  change (match (selectBaseWitness inc out).val with
    | none => Comp.pure none
    | some (_, e) => _).val = _
  rw [hsel]
  simp only [Comp.bind_val', Comp.emit_val, hptr, hname]

end SSSP.Outer
