import SSSP.Outer.StoredNumericSupportPreparation

/-! Proof-only paper-block view of returned numeric grid arrays. Runtime
algorithms address `stars.blocks` and the retained cutoff/range arrays directly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

noncomputable def paperRepresentative (_out : StoredNumericGridPreparation columns base)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    {z : StateVertex (outerRadialParams D cert hmst) //(outerRadialParams D cert hmst).blockOf z=B} :=
  blockStateEquiv (outerRadialParams D cert hmst) B ⟨0,blockSize_pos _ B⟩

noncomputable def paperBlock (B : Fin (outerRadialParams D cert hmst).numBlocks) : Fin stars.blocks.size :=
  columns.ordinaryBlock (prep.ordinary.packing.index (out.paperRepresentative B).val)

 theorem paperBlock_eq (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (z : StateVertex (outerRadialParams D cert hmst)) (hz : (outerRadialParams D cert hmst).blockOf z=B) :
    out.paperBlock B=columns.ordinaryBlock (prep.ordinary.packing.index z) :=
  (columns.ordinaryBlock_same_iff (out.paperRepresentative B).val z).mpr
    ((out.paperRepresentative B).property.trans hz.symm)

 theorem paperCount (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    columns.counts (out.paperBlock B).castSucc=blockSize (outerRadialParams D cert hmst) B := by
  have hh := columns.counts_eq_block (out.paperRepresentative B).val
  simpa only [paperBlock,(out.paperRepresentative B).property] using hh

 theorem paperScale (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    outerScaleOf columns.scale (out.paperBlock B)=outerBlockScale D cert hmst B := by
  have hh := columns.scale_eq_block (out.paperRepresentative B).val
  simpa only [paperBlock,(out.paperRepresentative B).property] using hh

noncomputable def paperMinimum (B : Fin (outerRadialParams D cert hmst).numBlocks) :=
  columns.minimum (out.paperBlock B).castSucc
noncomputable def paperHasAtt (B : Fin (outerRadialParams D cert hmst).numBlocks) : Bool := (out.paperMinimum B).isSome
noncomputable def paperMinState (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    StateVertex (outerRadialParams D cert hmst) :=
  match out.paperMinimum B with
  | none => outerFallbackState D cert hmst
  | some (_,i) => prep.ordinary.packing.index.symm i

 theorem paperMinimum_some (B : Fin (outerRadialParams D cert hmst).numBlocks) (w : ℝ)
    (i : Fin prep.ordinary.packing.arrays.inverse.size) (h : out.paperMinimum B=some (w,i)) :
    (outerRadialParams D cert hmst).blockOf (prep.ordinary.packing.index.symm i)=B ∧
      augTheta D cert hmst (.ord (prep.ordinary.packing.index.symm i))=(w : WithTop ℝ) ∧
      ∀z : StateVertex (outerRadialParams D cert hmst),(outerRadialParams D cert hmst).blockOf z=B →
        augTheta D cert hmst (.ord (prep.ordinary.packing.index.symm i))≤augTheta D cert hmst (.ord z) := by
  have hm := buildStateArgminTable_minimizer (fun j =>(columns.ordinaryBlock j).castSucc) columns.theta
    (out.paperBlock B).castSucc w i (columns.minimum_eq ▸ h)
  let z := prep.ordinary.packing.index.symm i
  have hindex : prep.ordinary.packing.index z=i := prep.ordinary.packing.index.apply_symm_apply i
  have hz : (outerRadialParams D cert hmst).blockOf z=B := by
    have hgroup : columns.ordinaryBlock (prep.ordinary.packing.index z)=
        columns.ordinaryBlock (prep.ordinary.packing.index (out.paperRepresentative B).val) := by
      rw [hindex]
      exact Fin.castSucc_inj.mp hm.1
    exact ((columns.ordinaryBlock_same_iff z (out.paperRepresentative B).val).mp hgroup).trans
      (out.paperRepresentative B).property
  refine ⟨hz,?_,?_⟩
  · rw [←columns.theta_state_eq,hindex]
    exact hm.2.1
  · intro other hother
    have hgroup := (out.paperBlock_eq B other hother).symm
    have hh := hm.2.2 (prep.ordinary.packing.index other) (congrArg Fin.castSucc hgroup)
    rw [←hindex,columns.theta_state_eq,columns.theta_state_eq] at hh
    exact hh

 theorem paperHasAtt_iff (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    out.paperHasAtt B=true ↔ ∃z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z=B ∧ augTheta D cert hmst (.ord z)<⊤ := by
  constructor
  · intro h
    obtain ⟨⟨w,i⟩,hi⟩ := Option.isSome_iff_exists.mp h
    have hs := out.paperMinimum_some B w i hi
    exact ⟨_,hs.1,by rw [hs.2.1];exact WithTop.coe_lt_top w⟩
  · rintro ⟨z,hz,finite⟩
    cases hm : out.paperMinimum B with
    | some record => simp only [paperHasAtt,hm,Option.isSome_some]
    | none =>
        exfalso
        have hs := (buildStateArgminTable_spec (fun j =>(columns.ordinaryBlock j).castSucc) columns.theta
          (out.paperBlock B).castSucc ⊤).mp
            (by rw [←columns.minimum_eq];change ⊤≤WitnessedMinimum.value (out.paperMinimum B);rw [hm];exact le_refl _)
        have hh := hs (prep.ordinary.packing.index z) (congrArg Fin.castSucc (out.paperBlock_eq B z hz).symm)
        rw [columns.theta_state_eq] at hh
        exact not_lt_of_ge hh finite

 theorem paperMinState_spec (B : Fin (outerRadialParams D cert hmst).numBlocks) (h : out.paperHasAtt B=true) :
    (outerRadialParams D cert hmst).blockOf (out.paperMinState B)=B ∧
      ∀z : StateVertex (outerRadialParams D cert hmst),(outerRadialParams D cert hmst).blockOf z=B →
        augTheta D cert hmst (.ord (out.paperMinState B))≤augTheta D cert hmst (.ord z) := by
  obtain ⟨⟨w,i⟩,hi⟩ := Option.isSome_iff_exists.mp h
  have hs := out.paperMinimum_some B w i hi
  simp only [paperMinState,hi]
  exact ⟨hs.1,hs.2.2⟩

def cutoff (B : Fin stars.blocks.size) : ℝ := (out.result.cutoffs B).val
noncomputable def paperEntry (B : Fin (outerRadialParams D cert hmst).numBlocks) :=
  out.alignment.entry (out.paperBlock B)
noncomputable def paperName (B : Fin (outerRadialParams D cert hmst).numBlocks) :=
  outerEntryName (out.paperEntry B)
noncomputable def paperAligned (B : Fin (outerRadialParams D cert hmst).numBlocks) :=
  out.alignment.alignment.aligned (out.paperBlock B)

 theorem paperEntry_present (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (out.paperEntry B).isSome=out.paperHasAtt B := by
  rw [paperEntry,out.alignment.entry_eq,readStoredNumericBlockName_present]
  rfl

 theorem paperName_spec (B : Fin (outerRadialParams D cert hmst).numBlocks) (h : out.paperHasAtt B=true) :
    (∃idx : Fin cert.dict.length,(macroEdgesWithIdx D cert hmst idx).Nonempty ∧
      compressedName D cert hmst idx=out.paperName B) ∧ 0<out.paperName B ∧
      ∀th : ℝ,augTheta D cert hmst (.ord (out.paperMinState B))=(th : WithTop ℝ) →
        out.paperName B≤th ∧ th<outerF D cert*out.paperName B := by
  obtain ⟨⟨w,i⟩,hmin⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨idx,a,hread,hcache,positive,hlo,hhi⟩ :=
    readStoredNumericBlockName_some prep stars columns base (out.paperBlock B) w i hmin
  have hentry : out.paperEntry B=some (idx,a) := by
    change out.alignment.entry (out.paperBlock B)=_
    rw [out.alignment.entry_eq]
    exact hread
  have hname : out.paperName B=a := by rw [paperName,hentry];rfl
  have hs := storedNumericName_spec prep idx a hcache
  rw [hname]
  refine ⟨⟨idx,hs.1,hs.2.1⟩,positive,?_⟩
  intro th htheta
  have hstate : out.paperMinState B=prep.ordinary.packing.index.symm i := by rw [paperMinState,hmin]
  have hvalue := (out.paperMinimum_some B w i hmin).2.1
  rw [←hstate] at hvalue
  have htw : th=w := WithTop.coe_injective (htheta.symm.trans hvalue)
  subst th
  exact ⟨hlo,hhi⟩

 theorem paperAligned_iff (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    out.paperAligned B=true ↔ 2≤blockSize (outerRadialParams D cert hmst) B ∧
      out.paperHasAtt B=true ∧ out.paperName B≤outerF D cert^2*outerBlockScale D cert hmst B := by
  have hh := buildOuterAlignment_aligned D cert columns.counts columns.scale out.alignment.entry
    prep.edges.nameMinimum out.alignment.supportInputs.entry_name (out.paperBlock B)
  rw [←out.alignment.alignment_eq] at hh
  change out.paperAligned B=true ↔ 2≤columns.counts (out.paperBlock B).castSucc ∧
    (out.paperEntry B).isSome=true ∧out.paperName B≤outerF D cert^2*outerScaleOf columns.scale (out.paperBlock B) at hh
  rw [out.paperCount,out.paperScale,out.paperEntry_present] at hh
  exact hh

noncomputable def paperInputs : OuterGridInputs D cert hmst := by
  let S := out.result.support
  let H := out.alignment.supportInputs
  have names := prep.edges.nameMinimum_eq
  refine {
    hasAtt := out.paperHasAtt
    hasAtt_iff := out.paperHasAtt_iff
    minState := out.paperMinState
    minState_spec := out.paperMinState_spec
    name := out.paperName
    name_spec := out.paperName_spec
    aligned := out.paperAligned
    aligned_iff := out.paperAligned_iff
    grid := S.grid
    cover_corridor := ?_
    cover_name := ?_
    cover_aligned := ?_
    cutoff := fun B =>out.cutoff (out.paperBlock B)
    cutoff_aligned := ?_
    cutoff_notAligned := ?_ }
  · intro e he
    have hm : (G.w e,G.w e)∈S.supports := by
      rw [S.supports_eq]
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true he⟩,rfl⟩
    exact S.covers _ hm _ (le_refl _) (le_refl _)
  · intro idx used x hx1 hx2
    have hname : prep.edges.nameMinimum idx=some (compressedName D cert hmst idx) := by rw [names,if_pos used]
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp
      ((lowerOuterSupports_props D cert H idx).1 (by rw [hname];rfl))
    obtain ⟨a,ha,_,hla,_,_⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
    rw [hname] at ha
    cases ha
    rw [←S.lo_eq] at hl
    have hm : (l,outerF D cert^3*compressedName D cert hmst idx)∈S.supports := by
      rw [S.supports_eq]
      apply List.mem_append_right
      exact List.mem_filterMap.mpr ⟨idx,List.mem_finRange _,by simp [nameSupportSpec,hl,hname]⟩
    have hF := outerF_ge_one D cert
    have hF3 : outerF D cert≤outerF D cert^3 := by nlinarith
    have positive := storedNumericName_positive prep idx _ hname
    exact S.covers _ hm x (hla.trans hx1) (hx2.trans (mul_le_mul_of_nonneg_right hF3 positive.le))
  · intro B aligned x hx1 hx2
    have hal : out.alignment.alignment.aligned (out.paperBlock B)=true := aligned
    obtain ⟨⟨idx,a⟩,he⟩ := Option.isSome_iff_exists.mp (H.aligned_entry _ hal)
    have hpaper : out.paperName B=a := by change outerEntryName (out.alignment.entry (out.paperBlock B))=a;rw [he];rfl
    rw [hpaper] at hx1 hx2
    have hname := H.entry_name _ idx a he
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp
      ((lowerOuterSupports_props D cert H idx).1 (by rw [hname];rfl))
    obtain ⟨a',ha,_,hla,_,hlB⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
    rw [hname] at ha
    cases ha
    have halname : outerAlignedName out.alignment.alignment.aligned out.alignment.entry (out.paperBlock B)=some idx := by
      simp [outerAlignedName,hal,he]
    have hls : l≤outerBlockScale D cert hmst B := by rw [←out.paperScale];exact hlB _ halname
    rw [←S.lo_eq] at hl
    have hm : (l,outerF D cert^3*a)∈S.supports := by
      rw [S.supports_eq]
      apply List.mem_append_right
      exact List.mem_filterMap.mpr ⟨idx,List.mem_finRange _,by simp [nameSupportSpec,hl,hname]⟩
    exact S.covers _ hm x ((le_min hla hls).trans hx1) hx2
  · intro B aligned
    obtain ⟨j,hj,hlo,hhi⟩ := (out.result.cutoffs (out.paperBlock B)).property.1 aligned
    rw [out.paperScale] at hlo hhi
    exact ⟨j,hj,hlo,hhi⟩
  · intro B notAligned
    have hh := (out.result.cutoffs (out.paperBlock B)).property.2 notAligned
    exact hh.trans (out.paperScale B)

noncomputable def paperCtx : OuterGridCtx D cert hmst := mkOuterGridCtxOf D cert hmst out.paperInputs

 theorem paperCtx_cutoff (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    out.paperCtx.blkCutoff B=out.cutoff (out.paperBlock B) := rfl
 theorem paperCtx_grid : out.paperCtx.globGrid=out.result.support.grid := rfl

end StoredNumericGridPreparation
end SSSP.Outer
