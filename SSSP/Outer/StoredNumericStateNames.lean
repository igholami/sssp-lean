import SSSP.Outer.StoredNumericBlockNames

/-! Follow the actual retained B0 edge pointer to the stored routing name and
compressed-name cache. Every lookup is a separate counted array read. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  (prep : StoredOuterGraphPreparation D cert hmst tables) (stars : PreparedNumericOuterStars prep)
  (base : StoredNumericBaseWitnesses prep stars)

noncomputable def readStoredNumericStateName (v : Fin prep.special.size) : Comp (Option (Fin cert.dict.length×ℝ)) :=
  Comp.bind (Comp.emit .arrayRead (stars.blocks.stateBlock v)) fun B =>
  Comp.bind (Comp.emit .arrayRead (base.base B)) fun attainer =>
  Comp.bind (Comp.emit .branch attainer) fun attainer =>
    match attainer with
    | none => Comp.pure none
    | some (_,e) =>
      Comp.bind (Comp.emit .arrayRead prep.edges.incidences.records[e.val].name) fun pointer =>
      Comp.bind (Comp.emit .branch pointer) fun pointer =>
        match pointer with
        | none => Comp.pure none
        | some idx =>
          Comp.bind (Comp.emit .arrayRead (prep.edges.nameMinimum idx)) fun value =>
          Comp.bind (Comp.emit .branch value) fun value =>
            match value with
            | none => Comp.pure none
            | some a => Comp.emitN .arrayWrite 2 (some (idx,a))

theorem readStoredNumericStateName_cost (v : Fin prep.special.size) :
    (readStoredNumericStateName prep stars base v).cost≤9 := by
  unfold readStoredNumericStateName
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases hb : base.base (stars.blocks.stateBlock v) with
  | none => simp only [Comp.pure_cost];omega
  | some record =>
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases hp : prep.edges.incidences.records[record.2.val].name with
    | none => simp only [Comp.pure_cost];omega
    | some idx =>
      simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      cases hv : prep.edges.nameMinimum idx <;> simp only [Comp.pure_cost,Comp.emitN_cost] <;> omega

theorem readStoredNumericStateName_some (v : Fin prep.special.size) (w : ℝ)
    (finite : stars.values.threshold v=(w : WithTop ℝ)) :
    ∃idx a,(readStoredNumericStateName prep stars base v).val=some (idx,a) ∧
      prep.edges.nameMinimum idx=some a ∧ 0<a ∧ a≤w ∧ w<outerF D cert*a := by
  let z := prep.special.index.symm v
  let B := stars.blocks.stateBlock v
  have hindex : prep.special.index z=v := prep.special.index.apply_symm_apply v
  have htheta : augTheta D cert hmst z=(w : WithTop ℝ) := by
    rw [←stars.values.threshold_eq,hindex]
    exact finite
  have hblock : stars.blocks.stateBlock (prep.special.index z)=B := by rw [hindex]
  have hb0finite := (outer_bottleneck D cert hmst z).1.mpr
    (by rw [htheta];exact WithTop.coe_lt_top w)
  have hb0value := base.base_eq z
  rw [hblock] at hb0value
  obtain ⟨record,hrecord⟩ : ∃record,base.base B=some record := by
    cases hb : base.base B with
    | none =>
        rw [hb] at hb0value
        rw [←hb0value] at hb0finite
        exact False.elim (not_lt_of_ge le_top hb0finite)
    | some record => exact ⟨record,rfl⟩
  rcases record with ⟨b0,e⟩
  have hb0 : augB_0 D cert hmst z=(b0 : WithTop ℝ) := by
    rw [hrecord] at hb0value
    exact hb0value.symm
  have he := base.base_origin B b0 e hrecord
  let input := storedOuterSeedInput (hmst:=hmst) prep.edges.incidences
  let original := input.index e
  have hm : (outerRadialParams D cert hmst).isMacro original=true := (input.macro_eq e).symm.trans he.1
  have hw : (outerPrunedGraph D cert hmst).w original=b0 := (input.weight_eq e).symm.trans he.2
  let idx := outerMacroDictIdx D cert hmst original hm
  have hused : (macroEdgesWithIdx D cert hmst idx).Nonempty :=
    ⟨original,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,rfl⟩⟩
  have hpointer : prep.edges.incidences.records[e.val].name=some idx := by
    rw [prep.edges.incidences.record_at]
    exact storedMacroName_pointer D cert hmst tables original hm
  have hname : prep.edges.nameMinimum idx=some (compressedName D cert hmst idx) := by
    rw [prep.edges.nameMinimum_eq,if_pos hused]
  refine ⟨idx,compressedName D cert hmst idx,?_,hname,storedNumericName_positive prep idx _ hname,?_⟩
  · simp only [readStoredNumericStateName,Comp.bind_val',Comp.emit_val,show stars.blocks.stateBlock v=B from rfl,hrecord,hpointer,hname,Comp.emitN_val]
  · exact compressedName_bounds_of_base_witness D cert hmst htheta hb0 original hm hw

end SSSP.Outer
