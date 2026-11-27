import SSSP.Outer.StoredNumericBlockNames
import SSSP.Outer.StoredNumericGridGeometry
import SSSP.Outer.OuterGridStages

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
  (columns : StoredNumericGridTables prep stars) (base : StoredNumericBaseWitnesses prep stars)

 theorem numericOuterSupportInputs
    (entries : Fin stars.blocks.size → Option (Fin cert.dict.length×ℝ))
    (entries_eq : ∀B,entries B=(readStoredNumericBlockName prep stars columns base B).val) :
    OuterSupportInputs D cert
      (buildOuterAlignment D cert columns.counts columns.scale entries prep.edges.nameMinimum).val.aligned
      entries (outerScaleOf columns.scale) prep.edges.nameMinimum := by
  have he : ∀B idx a,entries B=some (idx,a) → prep.edges.nameMinimum idx=some a := by
    intro B idx a h
    exact readStoredNumericBlockName_entry prep stars columns base B idx a ((entries_eq B).symm.trans h)
  have hal := buildOuterAlignment_aligned D cert columns.counts columns.scale entries prep.edges.nameMinimum he
  refine ⟨storedNumericName_positive prep,he,(fun B hB =>((hal B).mp hB).2.1),?_⟩
  intro B idx a aligned entry
  obtain ⟨count,attached,lower⟩ := (hal B).mp aligned
  have lower' : a≤outerF D cert^2*outerScaleOf columns.scale B := by
    simpa only [entry,outerEntryName] using lower
  cases hm : columns.minimum B.castSucc with
  | none =>
      have hn := readStoredNumericBlockName_none prep stars columns base B hm
      have hbad := (entries_eq B).trans hn
      rw [entry] at hbad
      cases hbad
  | some record =>
      rcases record with ⟨w,i⟩
      have origin := buildStateArgminTable_origin (fun j =>(columns.ordinaryBlock j).castSucc) columns.theta
        B.castSucc w i (columns.minimum_eq ▸ hm)
      have hiB := Fin.castSucc_inj.mp origin.1
      let z := prep.ordinary.packing.index.symm i
      have hindex : prep.ordinary.packing.index z=i := prep.ordinary.packing.index.apply_symm_apply i
      have hcount := columns.counts_eq_block z
      rw [hindex,hiB] at hcount
      have hscale := columns.scale_eq_block z
      rw [hindex,hiB] at hscale
      have scalePos : 0<outerScaleOf columns.scale B := by
        rw [hscale]
        apply outerBlockScale_pos D cert hmst
        rw [←hcount]
        exact count
      obtain ⟨otherIdx,otherName,selected,named,positive,hlo,hhi⟩ :=
        readStoredNumericBlockName_some prep stars columns base B w i hm
      have pairEq : some (otherIdx,otherName)=some (idx,a) :=
        selected.symm.trans ((entries_eq B).symm.trans entry)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pairEq)
      have theta : augTheta D cert hmst (.ord z)=(w : WithTop ℝ) := by
        rw [←columns.theta_state_eq,hindex]
        exact origin.2
      have finite := (outer_bottleneck D cert hmst (.ord z)).1.mpr
        (by rw [theta];exact WithTop.coe_lt_top w)
      obtain ⟨b0,hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt finite)
      have radius := ((outer_bottleneck D cert hmst (.ord z)).2 b0 w hb0.symm theta).1
      have scaleLe : outerBlockScale D cert hmst ((outerRadialParams D cert hmst).blockOf z)≤
          D.r ((outerRadialParams D cert hmst).statePhys z) := outerBlockScale_le D cert hmst rfl
      have hF := outerF_ge_one D cert
      have hF2 : (1:ℝ)≤outerF D cert^2 := one_le_pow₀ hF
      have hF3 : outerF D cert≤outerF D cert^3 := by
        calc
          outerF D cert=1*outerF D cert := by ring
          _ ≤ outerF D cert^2*outerF D cert :=
            mul_le_mul_of_nonneg_right hF2 (zero_le_one.trans hF)
          _ = outerF D cert^3 := by ring
      refine ⟨scalePos,lower',?_⟩
      have hs : outerScaleOf columns.scale B≤w := by rw [hscale];exact scaleLe.trans radius
      exact (hs.trans hhi.le).trans (mul_le_mul_of_nonneg_right hF3 positive.le)

structure StoredNumericAlignment where
  entry : Fin stars.blocks.size → Option (Fin cert.dict.length×ℝ)
  entry_eq : ∀B,entry B=(readStoredNumericBlockName prep stars columns base B).val
  alignment : OuterAlignment stars.blocks.size cert.dict.length
  alignment_eq : alignment=(buildOuterAlignment D cert columns.counts columns.scale entry prep.edges.nameMinimum).val
  supportInputs : OuterSupportInputs D cert alignment.aligned entry (outerScaleOf columns.scale) prep.edges.nameMinimum

noncomputable def buildStoredNumericAlignment : Comp (StoredNumericAlignment columns base) := by
  let entries := buildDependentTable (readStoredNumericBlockName prep stars columns base)
  have he : ∀B,entries.val B=(readStoredNumericBlockName prep stars columns base B).val :=
    fun B => buildDependentTable_val _ B
  let alignment := buildOuterAlignment D cert columns.counts columns.scale entries.val prep.edges.nameMinimum
  exact {
    val := ⟨entries.val,he,alignment.val,rfl,numericOuterSupportInputs columns base entries.val he⟩
    trace := entries.trace++alignment.trace }

 theorem buildStoredNumericAlignment_cost :
    (buildStoredNumericAlignment columns base).cost≤
      100*(1142*stars.blocks.size+cert.dict.length*((Nat.log 2 stars.blocks.size+1)*(2*outerFExp D cert+1)+9)) := by
  let entries := buildDependentTable (readStoredNumericBlockName prep stars columns base)
  have he : entries.cost≤12*stars.blocks.size := by
    rw [buildDependentTable_cost]
    have hs : ∀bs : List (Fin stars.blocks.size),
        (bs.map (fun B =>(readStoredNumericBlockName prep stars columns base B).cost)).sum≤10*bs.length := by
      intro bs
      induction bs with
      | nil => simp
      | cons B rest ih =>
          have hh := readStoredNumericBlockName_cost prep stars columns base B
          simp only [List.map_cons,List.sum_cons,List.length_cons]
          omega
    have hh := hs (List.finRange stars.blocks.size)
    rw [List.length_finRange] at hh
    omega
  have ha := buildOuterAlignment_cost_reference D cert columns.counts columns.scale entries.val prep.edges.nameMinimum
  unfold buildStoredNumericAlignment
  simp only [Comp.cost,List.length_append]
  change entries.cost+(buildOuterAlignment D cert columns.counts columns.scale entries.val prep.edges.nameMinimum).cost≤_
  omega
end SSSP.Outer
