import SSSP.Outer.StoredNumericGridView
import SSSP.Outer.OuterSupportMinimumExt

/-! Erased reference view for existing outer correctness lemmas. Operational
loops use the retained numeric arrays, never this canonical block view or its
legacy incoming/outgoing witness fields. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
namespace StoredNumericGridPreparation
variable (out : StoredNumericGridPreparation columns base)

 theorem paper_lowering_eq : out.result.support.lo=
    (lowerOuterSupports out.paperAligned out.paperEntry
      (fun B =>outerScaleOf columns.scale (out.paperBlock B))
      (List.finRange (outerRadialParams D cert hmst).numBlocks) prep.edges.nameMinimum).val := by
  have catalogue : ∀idx s,
      (∃B,outerAlignedName out.paperAligned out.paperEntry B=some idx ∧
        outerScaleOf columns.scale (out.paperBlock B)=s) ↔
      (∃B,outerAlignedName out.alignment.alignment.aligned out.alignment.entry B=some idx ∧
        outerScaleOf columns.scale B=s) := by
    intro idx s
    constructor
    · rintro ⟨B,hname,hscale⟩
      exact ⟨out.paperBlock B,hname,hscale⟩
    · rintro ⟨B,hname,hscale⟩
      have aligned : out.alignment.alignment.aligned B=true := by
        by_contra bad
        simp only [outerAlignedName,if_neg bad] at hname
        cases hname
      have present : (columns.minimum B.castSucc).isSome=true := by
        rw [←readStoredNumericBlockName_present prep stars columns base B,←out.alignment.entry_eq]
        exact out.alignment.supportInputs.aligned_entry B aligned
      obtain ⟨⟨w,i⟩,hmin⟩ := Option.isSome_iff_exists.mp present
      have origin := buildStateArgminTable_origin (fun j =>(columns.ordinaryBlock j).castSucc) columns.theta
        B.castSucc w i (columns.minimum_eq ▸ hmin)
      let z := prep.ordinary.packing.index.symm i
      have hp : out.paperBlock ((outerRadialParams D cert hmst).blockOf z)=B := by
        rw [out.paperBlock_eq _ z rfl]
        simpa only [z,Equiv.apply_symm_apply] using Fin.castSucc_inj.mp origin.1
      refine ⟨(outerRadialParams D cert hmst).blockOf z,?_,?_⟩
      · simpa only [outerAlignedName,paperAligned,paperEntry,hp] using hname
      · simpa only [hp] using hscale
  have he := lowerOuterSupports_catalogue_ext out.paperAligned out.paperEntry
    (fun B =>outerScaleOf columns.scale (out.paperBlock B)) out.alignment.alignment.aligned out.alignment.entry
    (outerScaleOf columns.scale) prep.edges.nameMinimum catalogue
  exact out.result.support.lo_eq.trans he.symm

noncomputable def paperSupport : OuterSupportGrid D cert out.paperAligned out.paperEntry
    (fun B =>outerScaleOf columns.scale (out.paperBlock B)) prep.edges.nameMinimum where
  lo := out.result.support.lo
  lo_eq := out.paper_lowering_eq
  supports := out.result.support.supports
  supports_eq := out.result.support.supports_eq
  grid := out.result.support.grid
  covers := out.result.support.covers
  grid_len := out.result.support.grid_len

noncomputable def paperPreparation : OuterGridPreparation D cert hmst := by
  let S := out.result.support
  let H := out.alignment.supportInputs
  let minimum := fun B : Fin (outerRadialParams D cert hmst).numBlocks =>
    (out.paperMinimum B).map (fun r =>(r.1,outerStateEquiv D cert hmst (.ord (prep.ordinary.packing.index.symm r.2))))
  refine {
    inputs := out.paperInputs
    entry := out.paperEntry
    scale := fun B =>outerScaleOf columns.scale (out.paperBlock B)
    names := prep.edges.nameMinimum
    support := out.paperSupport
    ranges := out.result.ranges
    grid_eq := rfl
    entry_value := ?_
    entry_name := ?_
    scale_eq := out.paperScale
    aligned_entry := ?_
    aligned_lower := ?_
    incoming := (buildOuterIncomingWitnesses D cert hmst).val
    outgoing := (buildOuterOutgoingWitnesses D cert hmst).val
    incoming_eq := rfl
    outgoing_eq := rfl
    names_eq := ?_
    name_lower := ?_
    minimum := minimum
    minimum_present := ?_
    minimum_theta := ?_
    minimum_supported := ?_ }
  · intro B idx a he
    change outerEntryName (out.paperEntry B)=a
    rw [he]
    rfl
  · intro B idx a he
    exact H.entry_name (out.paperBlock B) idx a he
  · intro B hal
    rw [out.paperEntry_present]
    exact ((out.paperAligned_iff B).mp hal).2.1
  · intro B idx a hal he
    have hname := H.entry_name (out.paperBlock B) idx a he
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((lowerOuterSupports_props D cert H idx).1 (by rw [hname];rfl))
    obtain ⟨a',ha,positive,hla,_,hlB⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
    rw [hname] at ha
    cases ha
    have halname : outerAlignedName out.alignment.alignment.aligned out.alignment.entry (out.paperBlock B)=some idx := by
      have hraw : out.alignment.alignment.aligned (out.paperBlock B)=true := hal
      have heraw : out.alignment.entry (out.paperBlock B)=some (idx,a) := he
      simp [outerAlignedName,hraw,heraw]
    rw [←S.lo_eq] at hl
    exact ⟨l,hl,hname,positive,hla,hlB _ halname⟩
  · funext idx
    rw [prep.edges.nameMinimum_eq,buildOuterNameTable_eq]
  · intro idx a hname
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((lowerOuterSupports_props D cert H idx).1 (by rw [hname];rfl))
    obtain ⟨a',ha,positive,hla,_,_⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
    rw [hname] at ha
    cases ha
    rw [←S.lo_eq] at hl
    exact ⟨l,hl,positive,hla⟩
  · intro B
    change ((out.paperMinimum B).map _).isSome=(out.paperEntry B).isSome
    rw [out.paperEntry_present]
    unfold paperHasAtt
    cases out.paperMinimum B <;> rfl
  · intro B w id hm
    obtain ⟨⟨w0,i⟩,hmin,hpair⟩ := Option.map_eq_some_iff.mp hm
    have hw := congrArg Prod.fst hpair
    have hid := congrArg Prod.snd hpair
    change w0=w at hw
    change outerStateEquiv D cert hmst (.ord (prep.ordinary.packing.index.symm i))=id at hid
    rw [←hid,Equiv.symm_apply_apply,←hw]
    exact (out.paperMinimum_some B w0 i hmin).2.1
  · intro B w id idx a hm he
    obtain ⟨⟨w0,i⟩,hmin,hpair⟩ := Option.map_eq_some_iff.mp hm
    have hw : w0=w := congrArg Prod.fst hpair
    obtain ⟨j,a',selected,hname',positive,hlo,hhi⟩ :=
      readStoredNumericBlockName_some prep stars columns base (out.paperBlock B) w0 i hmin
    have hentry : out.paperEntry B=some (j,a') := by
      change out.alignment.entry (out.paperBlock B)=_
      rw [out.alignment.entry_eq]
      exact selected
    have pair : (j,a')=(idx,a) := Option.some.inj (hentry.symm.trans he)
    have valueEq : a'=a := congrArg Prod.snd pair
    rw [valueEq] at positive hlo hhi
    have hname := H.entry_name (out.paperBlock B) idx a he
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((lowerOuterSupports_props D cert H idx).1 (by rw [hname];rfl))
    obtain ⟨a'',ha,_,hla,_,_⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
    rw [hname] at ha
    cases ha
    rw [←S.lo_eq] at hl
    have hF := outerF_ge_one D cert
    have hF3 : outerF D cert≤outerF D cert^3 := by nlinarith
    refine ⟨l,hl,hname,?_,?_⟩
    · rw [←hw]
      exact hla.trans hlo
    · rw [←hw]
      exact hhi.le.trans (mul_le_mul_of_nonneg_right hF3 positive.le)

 theorem paperPreparation_inputs : out.paperPreparation.inputs=out.paperInputs := rfl
 theorem paperPreparation_ctx : mkOuterGridCtxOf D cert hmst out.paperPreparation.inputs=out.paperCtx := rfl
 theorem paperPreparation_ranges (idx : Fin cert.dict.length) :
    (out.paperPreparation.ranges idx).val=(out.result.ranges idx).val := rfl
 theorem paperPreparation_grid : out.paperPreparation.support.grid=out.result.support.grid := rfl
end StoredNumericGridPreparation
end SSSP.Outer
