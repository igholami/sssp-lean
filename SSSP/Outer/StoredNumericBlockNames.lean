import SSSP.Outer.PreparedNumericOuterBase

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
  (columns : StoredNumericGridTables prep stars) (base : StoredNumericBaseWitnesses prep stars)

noncomputable def readStoredNumericBlockName (B : Fin stars.blocks.size) : Comp (Option (Fin cert.dict.length×ℝ)) :=
  Comp.bind (Comp.emit .arrayRead (columns.minimum B.castSucc)) fun minimum =>
  Comp.bind (Comp.emit .branch minimum) fun minimum =>
    match minimum with
    | none => Comp.pure none
    | some _ =>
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

 theorem readStoredNumericBlockName_cost (B : Fin stars.blocks.size) :
    (readStoredNumericBlockName prep stars columns base B).cost≤10 := by
  unfold readStoredNumericBlockName
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases hm : columns.minimum B.castSucc with
  | none => simp only [Comp.pure_cost];omega
  | some record =>
      simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      cases hb : base.base B with
      | none => simp only [Comp.pure_cost];omega
      | some record =>
          simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
          cases hp : prep.edges.incidences.records[record.2.val].name with
          | none => simp only [Comp.pure_cost];omega
          | some idx =>
              simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
              cases hv : prep.edges.nameMinimum idx <;> simp only [Comp.pure_cost,Comp.emitN_cost] <;> omega

 theorem readStoredNumericBlockName_none (B : Fin stars.blocks.size)
    (h : columns.minimum B.castSucc=none) : (readStoredNumericBlockName prep stars columns base B).val=none := by
  simp only [readStoredNumericBlockName,Comp.bind_val',Comp.emit_val,h,Comp.pure_val]

 theorem readStoredNumericBlockName_entry (B : Fin stars.blocks.size) (idx : Fin cert.dict.length) (a : ℝ)
    (h : (readStoredNumericBlockName prep stars columns base B).val=some (idx,a)) :
    prep.edges.nameMinimum idx=some a := by
  unfold readStoredNumericBlockName at h
  simp only [Comp.bind_val',Comp.emit_val] at h
  cases hm : columns.minimum B.castSucc with
  | none => simp only [hm,Comp.pure_val,reduceCtorEq] at h
  | some record =>
      rw [hm] at h
      simp only [Comp.bind_val',Comp.emit_val] at h
      cases hb : base.base B with
      | none => simp only [hb,Comp.pure_val,reduceCtorEq] at h
      | some record =>
          rw [hb] at h
          simp only [Comp.bind_val',Comp.emit_val] at h
          cases hp : prep.edges.incidences.records[record.2.val].name with
          | none => simp only [hp,Comp.pure_val,reduceCtorEq] at h
          | some j =>
              rw [hp] at h
              simp only [Comp.bind_val',Comp.emit_val] at h
              cases hv : prep.edges.nameMinimum j with
              | none => simp only [hv,Comp.pure_val,reduceCtorEq] at h
              | some value =>
                  simp only [hv,Comp.emitN_val,Option.some.injEq,Prod.mk.injEq] at h
                  rcases h with ⟨rfl,rfl⟩
                  exact hv

 theorem storedNumericName_positive (idx : Fin cert.dict.length) (a : ℝ)
    (h : prep.edges.nameMinimum idx=some a) : 0<a := by
  rw [prep.edges.nameMinimum_eq] at h
  split_ifs at h with used
  obtain ⟨e,he⟩ := used
  obtain ⟨hm,hi⟩ := (Finset.mem_filter.mp he).2
  have positive := (outerMacroName_bounds D cert hmst e hm).1
  change 0<compressedName D cert hmst (outerMacroDictIdx D cert hmst e hm) at positive
  rw [hi] at positive
  cases h
  exact positive

 theorem readStoredNumericBlockName_some (B : Fin stars.blocks.size) (w : ℝ)
    (i : Fin prep.ordinary.packing.arrays.inverse.size) (minimum : columns.minimum B.castSucc=some (w,i)) :
    ∃idx a,(readStoredNumericBlockName prep stars columns base B).val=some (idx,a) ∧
      prep.edges.nameMinimum idx=some a ∧ 0<a ∧ a≤w ∧ w<outerF D cert*a := by
  have horigin := buildStateArgminTable_origin (fun j =>(columns.ordinaryBlock j).castSucc) columns.theta
    B.castSucc w i (columns.minimum_eq ▸ minimum)
  have hiB : columns.ordinaryBlock i=B := Fin.castSucc_inj.mp horigin.1
  let z := prep.ordinary.packing.index.symm i
  have hindex : prep.ordinary.packing.index z=i := prep.ordinary.packing.index.apply_symm_apply i
  have htheta : augTheta D cert hmst (.ord z)=(w : WithTop ℝ) := by
    rw [←columns.theta_state_eq,hindex]
    exact horigin.2
  have hblock : stars.blocks.stateBlock (prep.special.index (.ord z))=B := by
    rw [←columns.ordinaryBlock_state_eq,hindex,hiB]
  have hb0finite := (outer_bottleneck D cert hmst (.ord z)).1.mpr
    (by rw [htheta];exact WithTop.coe_lt_top w)
  have hb0value := base.base_eq (.ord z)
  rw [hblock] at hb0value
  obtain ⟨record,hrecord⟩ : ∃record,base.base B=some record := by
    cases hb : base.base B with
    | none =>
        rw [hb] at hb0value
        rw [←hb0value] at hb0finite
        exact False.elim (not_lt_of_ge le_top hb0finite)
    | some record => exact ⟨record,rfl⟩
  rcases record with ⟨b0,e⟩
  have hb0 : augB_0 D cert hmst (.ord z)=(b0 : WithTop ℝ) := by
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
  · simp only [readStoredNumericBlockName,Comp.bind_val',Comp.emit_val,minimum,hrecord,hpointer,hname,Comp.emitN_val]
  · exact compressedName_bounds_of_base_witness D cert hmst htheta hb0 original hm hw

 theorem readStoredNumericBlockName_present (B : Fin stars.blocks.size) :
    ((readStoredNumericBlockName prep stars columns base B).val).isSome=(columns.minimum B.castSucc).isSome := by
  cases hm : columns.minimum B.castSucc with
  | none => rw [readStoredNumericBlockName_none prep stars columns base B hm];rfl
  | some record =>
      obtain ⟨idx,a,he,_⟩ := readStoredNumericBlockName_some prep stars columns base B record.1 record.2 hm
      rw [he]
      rfl

 theorem storedNumericName_spec (idx : Fin cert.dict.length) (a : ℝ)
    (h : prep.edges.nameMinimum idx=some a) :
    (macroEdgesWithIdx D cert hmst idx).Nonempty ∧ compressedName D cert hmst idx=a ∧ 0<a := by
  have positive := storedNumericName_positive prep idx a h
  rw [prep.edges.nameMinimum_eq] at h
  split_ifs at h with used
  exact ⟨used,Option.some.inj h,positive⟩

end SSSP.Outer
