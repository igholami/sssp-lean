import SSSP.Outer.OuterGridConstruction
import SSSP.Local.WindowClassifiedEvents

/-! Aligned block edges use the retained name range, including the boundary
case where the support's lower real endpoint lies above the edge weight but
both lie in the cutoff's same grid class. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

theorem outerAlignedBlockWeight_upper (I : OuterGridInputs D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : I.aligned B = true)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    (blockMultigraph (outerRadialParams D cert hmst) B).w e ≤ outerF D cert ^ 3 * I.name B := by
  obtain ⟨hns, hatt, _⟩ := (I.aligned_iff B).mp hal
  obtain ⟨z, hz, hzlt⟩ := (I.hasAtt_iff B).mp hatt
  have hminlt := lt_of_le_of_lt ((I.minState_spec B hatt).2 z hz) hzlt
  obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hminlt)
  obtain ⟨_, hthlt⟩ := (I.name_spec B hatt).2.2 th hth.symm
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt
    ((outer_bottleneck D cert hmst (.ord (I.minState B))).1.mpr hminlt))
  have hr := ((outer_bottleneck D cert hmst (.ord (I.minState B))).2 b0 th hb0.symm hth.symm).1
  have hs := outerBlockScale_le D cert hmst (I.minState_spec B hatt).1
  have hscale : outerBlockScale D cert hmst B ≤ th := hs.trans hr
  have hw := outer_blockMultigraph_edge_le D cert hmst B e
  have hratio : 4*(16:ℝ)^2*(D.h:ℝ) < outerF D cert := by linarith [outer_edge_ratio_lt_F D cert]
  have hscalepos := outerBlockScale_pos D cert hmst hns
  have hapos := (I.name_spec B hatt).2.1
  have hF := outerF_ge_two D cert
  have hupper : (blockMultigraph (outerRadialParams D cert hmst) B).w e ≤
      outerF D cert * (outerF D cert * I.name B) := by nlinarith
  have hpow : outerF D cert ^ 2 ≤ outerF D cert ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith

theorem outerAlignedBlockRange_coverage (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (idx : Fin cert.dict.length) (a : ℝ) (hentry : p.entry B = some (idx, a))
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (habove : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e) :
    ∃ lo hi, (p.ranges idx).val = some (lo, hi) ∧
      ∃ i : Fin p.support.grid.len,
        p.support.grid.base i ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e ∧
        (blockMultigraph (outerRadialParams D cert hmst) B).w e < 2*p.support.grid.base i ∧
        lo ≤ i.val ∧ i.val ≤ hi := by
  obtain ⟨l, hl, ha, hlpos, hla, hlscale⟩ := p.aligned_lower B idx a hal hentry
  rw [p.scale_eq] at hlscale
  have hupper := outerAlignedBlockWeight_upper p.inputs B hal e
  rw [p.entry_value B idx a hentry] at hupper
  obtain ⟨lo, hi, hr, hbounds⟩ := (p.ranges idx).property.1 l a hl ha
  refine ⟨lo, hi, hr, ?_⟩
  by_cases hlow : l ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e
  · have hmem : (l, outerF D cert ^ 3 * a) ∈ p.support.supports := by
      rw [p.support.supports_eq]
      apply List.mem_append_right
      exact List.mem_filterMap.mpr ⟨idx, List.mem_finRange _, by simp [nameSupportSpec, hl, ha]⟩
    obtain ⟨i, hil, hih⟩ := p.support.covers _ hmem _ hlow hupper
    exact ⟨i, hil, hih, hbounds _ hlow hupper i hil hih⟩
  · have hcutoff := p.inputs.cutoff_aligned B hal
    rw [p.grid_eq] at hcutoff
    obtain ⟨i, hcut, _, hscale⟩ := hcutoff
    have hil : p.support.grid.base i ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e := by
      rw [← hcut]; exact habove
    have hih : (blockMultigraph (outerRadialParams D cert hmst) B).w e < 2*p.support.grid.base i := by
      exact ((lt_of_not_ge hlow).trans_le hlscale).trans hscale
    have hll : p.support.grid.base i ≤ l := hil.trans (le_of_lt (lt_of_not_ge hlow))
    have hlu : l < 2*p.support.grid.base i := hlscale.trans_lt hscale
    have hF := outerF_ge_one D cert
    have hapos : 0 ≤ a := (hlpos.trans_le hla).le
    have hla_upper : l ≤ outerF D cert ^ 3 * a :=
      hla.trans (le_mul_of_one_le_left hapos (one_le_pow₀ hF))
    exact ⟨i, hil, hih, hbounds l (le_refl _) hla_upper i hll hlu⟩

end SSSP.Outer
