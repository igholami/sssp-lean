import SSSP.Outer.StoredNumericStateNames
import SSSP.Outer.StoredNumericGridView
import SSSP.Outer.OuterActivationClasses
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

variable {tables : AuxEdgeTables D cert}
  (prep : StoredOuterGraphPreparation D cert hmst tables) (stars : PreparedNumericOuterStars prep)
  {columns : StoredNumericGridTables prep stars} (base : StoredNumericBaseWitnesses prep stars)
  (grid : StoredNumericGridPreparation columns base)

private theorem numericNameLower (idx : Fin cert.dict.length) (a : ℝ)
    (ha : prep.edges.nameMinimum idx=some a) :
    ∃l,grid.result.support.lo idx=some l ∧ 0<l ∧ l≤a := by
  let H := grid.alignment.supportInputs
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((lowerOuterSupports_props D cert H idx).1 (by rw [ha];rfl))
  obtain ⟨a',ha',positive,hla,_,_⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
  rw [ha] at ha'
  cases ha'
  rw [←grid.result.support.lo_eq] at hl
  exact ⟨l,hl,positive,hla⟩

/-- The finite branch reads a name through the actual stored base witnesses,
then searches the corresponding retained range. -/
noncomputable def classifyStoredNumericActivation  (v : Fin prep.special.size) :
    Comp {out : Option (ClassifiedJoinRecord grid.result.support.grid (prep.special.size+G.n)) //
      out.map ClassifiedJoinRecord.original = outerActivationRecord prep.special.index stars.values.threshold v} := by
  let th := Comp.emit .arrayRead (stars.values.threshold v)
  let branch := Comp.emit .branch th.val
  let run : Comp {out : Option (ClassifiedJoinRecord grid.result.support.grid (prep.special.size+G.n)) //
      out.map ClassifiedJoinRecord.original = outerActivationRecord prep.special.index stars.values.threshold v} :=
    match ht : branch.val with
    | ⊤ => Comp.pure ⟨none, by simp [outerActivationRecord, show stars.values.threshold v = ⊤ from ht]⟩
    | (w : ℝ) => by
      have ht' : stars.values.threshold v = (w : WithTop ℝ) := ht
      have htheta : augTheta D cert hmst (prep.special.index.symm v) = (w : WithTop ℝ) :=
        by rw [←stars.values.threshold_eq,Equiv.apply_symm_apply];exact ht'
      let name := readStoredNumericStateName prep stars base v
      let namedBranch := Comp.emit .branch name.val
      let finite : Comp {out : Option (ClassifiedJoinRecord grid.result.support.grid (prep.special.size+G.n)) //
        out.map ClassifiedJoinRecord.original = outerActivationRecord prep.special.index stars.values.threshold v} :=
        match hn : namedBranch.val with
        | none => by
          exact False.elim (by
            obtain ⟨idx, a, he, _⟩ := readStoredNumericStateName_some prep stars base v w ht'
            have hn' : name.val = none := hn
            rw [hn'] at he
            cases he)
        | some (idx, a) => by
          have hn' : name.val = some (idx, a) := hn
          let source := Comp.emit .wordAdd (Fin.castAdd G.n v)
          let physical := Comp.emit .arrayRead (prep.radial.state.physical v)
          let owner := Comp.emit .arrayRead (D.owner physical.val)
          let target := Comp.emit .wordAdd (Fin.natAdd prep.special.size owner.val)
          let weight := Comp.emit .realCopy w
          let event : OuterNamedJoinRecord D cert (n := prep.special.size+G.n) grid.result.support := {
            original := (source.val, target.val, weight.val)
            name := idx
            supported := by
              obtain ⟨idx', a', he, hname, hpos, hlo, hhi⟩ :=
                readStoredNumericStateName_some prep stars base v w ht'
              rw [hn'] at he
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
              obtain ⟨l, hl, _, hla⟩ := numericNameLower prep stars base grid idx a hname
              have hF := outerF_ge_two D cert
              have hcube : outerF D cert ≤ outerF D cert ^ 3 := by
                simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ outerF D cert by linarith)
                  (show (1 : ℕ) ≤ 3 by decide)
              exact ⟨l, a, hl, hname, hla.trans hlo,
                hhi.le.trans (mul_le_mul_of_nonneg_right hcube hpos.le)⟩ }
          let classified := classifyOuterNamedJoinRecord grid.result.support grid.result.ranges event
          exact {
            val := ⟨some classified.val.val, by
              simp only [Option.map_some, classified.val.property]
              simp [event, source, target, owner, physical, weight, prep.radial.state.physical_eq, outerActivationRecord, outerActivationOwner, ht', Comp.emit_val]⟩
            trace := source.trace ++ physical.trace ++ owner.trace ++ target.trace ++ weight.trace ++ classified.trace }
      exact { val := finite.val, trace := name.trace ++ namedBranch.trace ++ finite.trace }
  exact { val := run.val, trace := th.trace ++ branch.trace ++ run.trace }

theorem classifyStoredNumericActivation_cost  (v : Fin prep.special.size) :
    (classifyStoredNumericActivation prep stars base grid v).cost ≤
      48+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1) := by
  have hn := readStoredNumericStateName_cost prep stars base v
  unfold classifyStoredNumericActivation
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  split
  · change 1+1+0 ≤ _
    omega
  · simp only [List.length_append, Comp.emit, List.length_cons, List.length_nil]
    split
    · contradiction
    · simp only [List.length_append, Comp.emit, List.length_cons, List.length_nil]
      have hname : (readStoredNumericStateName prep stars base v).trace.length ≤ 9 := hn
      have hclass : ∀ e : OuterNamedJoinRecord D cert (n := prep.special.size+G.n) grid.result.support,
          (classifyOuterNamedJoinRecord grid.result.support grid.result.ranges e).trace.length ≤
            30+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) :=
        classifyOuterNamedJoinRecord_cost grid.result.support grid.result.ranges
      calc
        _ ≤ 1+1+(9+1+(1+1+1+1+1+(30+32*(Nat.clog 2 (5*outerFExp D cert+3)+1)))) := by
          gcongr
          exact hclass _
        _ ≤ _ := by omega

noncomputable def buildStoredNumericActivationClasses  :
    List (Fin prep.special.size) → Comp (List (ClassifiedJoinRecord grid.result.support.grid (prep.special.size+G.n)))
  | [] => Comp.pure []
  | v :: rest => Comp.bind (classifyStoredNumericActivation prep stars base grid v) fun head =>
      Comp.bind (buildStoredNumericActivationClasses rest) fun tail =>
        match head.val with
        | none => Comp.pure tail
        | some event => Comp.emit .arrayWrite (event :: tail)

theorem buildStoredNumericActivationClasses_originals 
    (states : List (Fin prep.special.size)) :
    (buildStoredNumericActivationClasses prep stars base grid states).val.map ClassifiedJoinRecord.original =
      states.filterMap (outerActivationRecord prep.special.index stars.values.threshold) := by
  induction states with
  | nil => rfl
  | cons v rest ih =>
    have hp := (classifyStoredNumericActivation prep stars base grid v).val.property
    simp only [buildStoredNumericActivationClasses, Comp.bind_val', List.filterMap_cons]
    cases he : (classifyStoredNumericActivation prep stars base grid v).val.val with
    | none =>
      rw [he] at hp
      simp only [Option.map_none] at hp
      simp only [hp.symm, Comp.pure_val, ih]
    | some event =>
      rw [he] at hp
      simp only [Option.map_some] at hp
      simp only [hp.symm, Comp.emit_val, List.map_cons, ih]

theorem buildStoredNumericActivationClasses_length 
    (states : List (Fin prep.special.size)) :
    (buildStoredNumericActivationClasses prep stars base grid states).val.length ≤ states.length := by
  have hh := congrArg List.length (buildStoredNumericActivationClasses_originals prep stars base grid states)
  rw [List.length_map] at hh
  rw [hh]
  exact List.length_filterMap_le _ _

theorem buildStoredNumericActivationClasses_cost 
    (states : List (Fin prep.special.size)) :
    (buildStoredNumericActivationClasses prep stars base grid states).cost ≤
      (49+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) * states.length := by
  induction states with
  | nil => rfl
  | cons v rest ih =>
    have hc := classifyStoredNumericActivation_cost prep stars base grid v
    simp only [buildStoredNumericActivationClasses, Comp.bind_cost', List.length_cons]
    split <;> simp only [Comp.pure_cost, Comp.emit_cost] <;> nlinarith

end SSSP.Outer
