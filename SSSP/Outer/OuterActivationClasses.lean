import SSSP.Outer.OuterStateNames
import SSSP.Outer.OuterEventClassification

/-! State-to-owner activation joins use each state's own stored θ and its own
attaining B₀ macro name. Auxiliary owner IDs use physical vertex IDs, so no
quotient enumeration is needed to assign these join endpoints. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

noncomputable def outerActivationOwner (z : AugState D cert hmst) : Fin G.n := D.owner (augPhys D cert hmst z)

noncomputable def outerActivationRecord {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ) (v : Fin n) : Option (WeightedMergeRecord (n+G.n)) :=
  match threshold v with
  | ⊤ => none
  | (w : ℝ) => some (Fin.castAdd G.n v, Fin.natAdd n (outerActivationOwner (index.symm v)), w)

/-- The finite branch reads a name through the actual stored base witnesses,
then searches the corresponding retained range. -/
noncomputable def classifyOuterActivation (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v)) (v : Fin n) :
    Comp {out : Option (ClassifiedJoinRecord p.support.grid (n+G.n)) //
      out.map ClassifiedJoinRecord.original = outerActivationRecord index threshold v} := by
  let th := Comp.emit .arrayRead (threshold v)
  let branch := Comp.emit .branch th.val
  let run : Comp {out : Option (ClassifiedJoinRecord p.support.grid (n+G.n)) //
      out.map ClassifiedJoinRecord.original = outerActivationRecord index threshold v} :=
    match ht : branch.val with
    | ⊤ => Comp.pure ⟨none, by simp [outerActivationRecord, show threshold v = ⊤ from ht]⟩
    | (w : ℝ) => by
      have ht' : threshold v = (w : WithTop ℝ) := ht
      have htheta : augTheta D cert hmst (index.symm v) = (w : WithTop ℝ) :=
        (hthreshold v).symm.trans ht'
      let name := readOuterStateNameRaw p (index.symm v)
      let namedBranch := Comp.emit .branch name.val
      let finite : Comp {out : Option (ClassifiedJoinRecord p.support.grid (n+G.n)) //
        out.map ClassifiedJoinRecord.original = outerActivationRecord index threshold v} :=
        match hn : namedBranch.val with
        | none => by
          exact False.elim (by
            obtain ⟨idx, a, he, _⟩ := readOuterStateNameRaw_spec p (index.symm v) w htheta
            have hn' : name.val = none := hn
            rw [hn'] at he
            cases he)
        | some (idx, a) => by
          have hn' : name.val = some (idx, a) := hn
          let source := Comp.emit .wordAdd (Fin.castAdd G.n v)
          let owner := Comp.emit .arrayRead (outerActivationOwner (index.symm v))
          let target := Comp.emit .wordAdd (Fin.natAdd n owner.val)
          let weight := Comp.emit .realCopy w
          let event : OuterNamedJoinRecord D cert (n := n+G.n) p.support := {
            original := (source.val, target.val, weight.val)
            name := idx
            supported := by
              obtain ⟨idx', a', he, hname, hpos, hlo, hhi⟩ :=
                readOuterStateNameRaw_spec p (index.symm v) w htheta
              rw [hn'] at he
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
              obtain ⟨l, hl, _, hla⟩ := p.name_lower idx a hname
              have hF := outerF_ge_two D cert
              have hcube : outerF D cert ≤ outerF D cert ^ 3 := by
                simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ outerF D cert by linarith)
                  (show (1 : ℕ) ≤ 3 by decide)
              exact ⟨l, a, hl, hname, hla.trans hlo,
                hhi.le.trans (mul_le_mul_of_nonneg_right hcube hpos.le)⟩ }
          let classified := classifyOuterNamedJoinRecord p.support p.ranges event
          exact {
            val := ⟨some classified.val.val, by
              simp only [Option.map_some, classified.val.property]
              simp [event, source, target, owner, weight, outerActivationRecord, ht', Comp.emit_val]⟩
            trace := source.trace ++ owner.trace ++ target.trace ++ weight.trace ++ classified.trace }
      exact { val := finite.val, trace := name.trace ++ namedBranch.trace ++ finite.trace }
  exact { val := run.val, trace := th.trace ++ branch.trace ++ run.trace }

theorem classifyOuterActivation_cost (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v)) (v : Fin n) :
    (classifyOuterActivation p index threshold hthreshold v).cost ≤
      50+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1) := by
  have hn := readOuterStateNameRaw_cost p (index.symm v)
  unfold classifyOuterActivation
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  split
  · change 1+1+0 ≤ _
    omega
  · simp only [List.length_append, Comp.emit, List.length_cons, List.length_nil]
    split
    · contradiction
    · simp only [List.length_append, Comp.emit, List.length_cons, List.length_nil]
      have hname : (readOuterStateNameRaw p (index.symm v)).trace.length ≤ 12 := hn
      have hclass : ∀ e : OuterNamedJoinRecord D cert (n := n+G.n) p.support,
          (classifyOuterNamedJoinRecord p.support p.ranges e).trace.length ≤
            30+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) :=
        classifyOuterNamedJoinRecord_cost p.support p.ranges
      calc
        _ ≤ 1+1+(12+1+(1+1+1+1+(30+32*(Nat.clog 2 (5*outerFExp D cert+3)+1)))) := by
          gcongr
          exact hclass _
        _ ≤ _ := by omega

noncomputable def buildOuterActivationClasses (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v)) :
    List (Fin n) → Comp (List (ClassifiedJoinRecord p.support.grid (n+G.n)))
  | [] => Comp.pure []
  | v :: rest => Comp.bind (classifyOuterActivation p index threshold hthreshold v) fun head =>
      Comp.bind (buildOuterActivationClasses p index threshold hthreshold rest) fun tail =>
        match head.val with
        | none => Comp.pure tail
        | some event => Comp.emit .arrayWrite (event :: tail)

theorem buildOuterActivationClasses_originals (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v))
    (states : List (Fin n)) :
    (buildOuterActivationClasses p index threshold hthreshold states).val.map ClassifiedJoinRecord.original =
      states.filterMap (outerActivationRecord index threshold) := by
  induction states with
  | nil => rfl
  | cons v rest ih =>
    have hp := (classifyOuterActivation p index threshold hthreshold v).val.property
    simp only [buildOuterActivationClasses, Comp.bind_val', List.filterMap_cons]
    cases he : (classifyOuterActivation p index threshold hthreshold v).val.val with
    | none =>
      rw [he] at hp
      simp only [Option.map_none] at hp
      simp only [hp.symm, Comp.pure_val, ih]
    | some event =>
      rw [he] at hp
      simp only [Option.map_some] at hp
      simp only [hp.symm, Comp.emit_val, List.map_cons, ih]

theorem buildOuterActivationClasses_length (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v))
    (states : List (Fin n)) :
    (buildOuterActivationClasses p index threshold hthreshold states).val.length ≤ states.length := by
  have hh := congrArg List.length (buildOuterActivationClasses_originals p index threshold hthreshold states)
  rw [List.length_map] at hh
  rw [hh]
  exact List.length_filterMap_le _ _

theorem buildOuterActivationClasses_cost (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v))
    (states : List (Fin n)) :
    (buildOuterActivationClasses p index threshold hthreshold states).cost ≤
      (51+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) * states.length := by
  induction states with
  | nil => rfl
  | cons v rest ih =>
    have hc := classifyOuterActivation_cost p index threshold hthreshold v
    simp only [buildOuterActivationClasses, Comp.bind_cost', List.length_cons]
    split <;> simp only [Comp.pure_cost, Comp.emit_cost] <;> nlinarith

end SSSP.Outer
