import SSSP.Outer.OuterStateGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Outer Macro Names, Alignment Factor `F`, Block Scales, and Subthreshold Atoms (Section 8.2)

Formalizes:
1. **Name-minimum compression and alignment factor `F`**: replaces each macro dictionary name by
   the least physical weight of any macro sharing that name, defines `outerFNat` / `outerF`, and
   proves the bottleneck and edge ratio bounds `< F`.
2. **Ordinary block scales (`outerBlockScale`)**: proves that every nonsingleton positive ordinary
   block `U` has `s_U = min_{z ∈ U} r_z > 0` and every intrastate edge in `U` has weight
   `≤ 4 * 16^2 * h * s_U`.
3. **Subthreshold atom properties (`outer_subthreshold_atom_spec`)**: proves that every `< t_U`
   join component inside a nonsingleton positive ordinary block (`t_U ≤ s_U`) has constant owner,
   constant `D.r`, lies in one pivot-deleted component of `T - A`, and has cardinality `< b`.
-/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 2: Compressed Macro Names, Alignment Factor `F`, and Block Scales (Lemma 8.4) -/

section OuterScales

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Helper: every macro edge `e` of `outerPrunedGraph` corresponds to a projected pivot edge
`projEdgeOfMacro e` in `projectedPivotGraph D`. -/
theorem outerPruned_macro_interowner (e : Fin (outerPrunedGraph D cert hmst).m)
    (hm : (outerRadialParams D cert hmst).isMacro e = true) :
    D.owner (G.u (outerPrunedOrigEdge D cert e)) ≠ D.owner (G.v (outerPrunedOrigEdge D cert e)) :=
  ((isOuterMacro_iff D cert (outerPrunedOrigEdge D cert e)).mp hm).1

/-- Dictionary index in `cert.dict` assigned to a macro edge `e` of `outerPrunedGraph`. -/
noncomputable def outerMacroDictIdx (e : Fin (outerPrunedGraph D cert hmst).m)
    (hm : (outerRadialParams D cert hmst).isMacro e = true) : Fin cert.dict.length :=
  cert.certIdx (edgeProjIdx D (outerPrunedOrigEdge D cert e)
    (outerPruned_macro_interowner D cert hmst e hm))

/-- Old name `λ_e` of a macro edge `e` of `outerPrunedGraph`. -/
noncomputable def outerMacroOldName (e : Fin (outerPrunedGraph D cert hmst).m)
    (hm : (outerRadialParams D cert hmst).isMacro e = true) : ℝ :=
  cert.dict[(outerMacroDictIdx D cert hmst e hm).val]'(outerMacroDictIdx D cert hmst e hm).isLt

theorem outerMacroOldName_bounds (e : Fin (outerPrunedGraph D cert hmst).m)
    (hm : (outerRadialParams D cert hmst).isMacro e = true) :
    0 < outerMacroOldName D cert hmst e hm ∧
    outerMacroOldName D cert hmst e hm / (2 * (D.h : ℝ) + 1) ≤
      (outerPrunedGraph D cert hmst).w e ∧
    (outerPrunedGraph D cert hmst).w e < 2 * cert.P * outerMacroOldName D cert hmst e hm := by
  have hne := outerPruned_macro_interowner D cert hmst e hm
  have hb := macro_weight_bounds D cert hmst (e := outerPrunedOrigEdge D cert e) hm
  have hlam : lambdaEdge D cert (outerPrunedOrigEdge D cert e) = outerMacroOldName D cert hmst e hm := by
    simp only [lambdaEdge, dif_pos hne, RouteCertificate.certWeight, outerMacroOldName, outerMacroDictIdx]
  rw [hlam] at hb
  have hpos : 0 < outerMacroOldName D cert hmst e hm := by
    obtain ⟨pe, hpe⟩ := cert.mem_range (edgeProjIdx D (outerPrunedOrigEdge D cert e) hne)
    have hpe' : (projectedPivotGraph D).a pe = outerMacroOldName D cert hmst e hm := hpe
    rw [← hpe']
    exact (projectedPivotGraph D).a_pos pe
  exact ⟨hpos, hb.1, hb.2⟩

/-- Set of macro edges in `outerPrunedGraph` having dictionary index `idx`. -/
noncomputable def macroEdgesWithIdx (idx : Fin cert.dict.length) :
    Finset (Fin (outerPrunedGraph D cert hmst).m) :=
  Finset.univ.filter fun e =>
    ∃ hm : (outerRadialParams D cert hmst).isMacro e = true,
      outerMacroDictIdx D cert hmst e hm = idx

/-- Compressed name for dictionary index `idx`: the minimum physical weight of any macro edge
with dictionary index `idx` (or `1` if unused). -/
noncomputable def compressedName (idx : Fin cert.dict.length) : ℝ :=
  if hne : (macroEdgesWithIdx D cert hmst idx).Nonempty then
    ((macroEdgesWithIdx D cert hmst idx).image (outerPrunedGraph D cert hmst).w).min'
      (hne.image _)
  else 1

/-- Compressed name of a macro edge `e` of `outerPrunedGraph`. -/
noncomputable def outerMacroName (e : Fin (outerPrunedGraph D cert hmst).m)
    (hm : (outerRadialParams D cert hmst).isMacro e = true) : ℝ :=
  compressedName D cert hmst (outerMacroDictIdx D cert hmst e hm)

/-- Any two macro edges sharing the same dictionary index have weights within factor
`2 * cert.P * (2 * D.h + 1)`, so `0 < outerMacroName e ≤ w(e) ≤ 2 * P * (2h + 1) * outerMacroName e`. -/
theorem outerMacroName_bounds (e : Fin (outerPrunedGraph D cert hmst).m)
    (hm : (outerRadialParams D cert hmst).isMacro e = true) :
    0 < outerMacroName D cert hmst e hm ∧
    outerMacroName D cert hmst e hm ≤ (outerPrunedGraph D cert hmst).w e ∧
    (outerPrunedGraph D cert hmst).w e ≤
      2 * cert.P * (2 * (D.h : ℝ) + 1) * outerMacroName D cert hmst e hm := by
  let idx := outerMacroDictIdx D cert hmst e hm
  have he_mem : e ∈ macroEdgesWithIdx D cert hmst idx := by
    simp only [macroEdgesWithIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hm, rfl⟩
  have hne : (macroEdgesWithIdx D cert hmst idx).Nonempty := ⟨e, he_mem⟩
  have hdef : outerMacroName D cert hmst e hm =
      ((macroEdgesWithIdx D cert hmst idx).image (outerPrunedGraph D cert hmst).w).min'
        (hne.image _) := by
    simp only [outerMacroName, compressedName, idx, dif_pos hne]
  have hmem_min := Finset.min'_mem
    ((macroEdgesWithIdx D cert hmst idx).image (outerPrunedGraph D cert hmst).w) (hne.image _)
  obtain ⟨e', he'_mem, he'_eq⟩ := Finset.mem_image.mp hmem_min
  obtain ⟨hm', hidx'⟩ := (Finset.mem_filter.mp he'_mem).2
  have hle : outerMacroName D cert hmst e hm ≤ (outerPrunedGraph D cert hmst).w e := by
    rw [hdef]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he_mem)
  have hpos : 0 < outerMacroName D cert hmst e hm := by
    rw [hdef, ← he'_eq]
    exact (outerPrunedGraph D cert hmst).w_pos e'
  have hb := outerMacroOldName_bounds D cert hmst e hm
  have hb' := outerMacroOldName_bounds D cert hmst e' hm'
  have hsame : outerMacroOldName D cert hmst e hm = outerMacroOldName D cert hmst e' hm' := by
    unfold outerMacroOldName
    exact congrArg (fun j : Fin cert.dict.length => cert.dict[j.val]'j.isLt) hidx'.symm
  have h2h_pos : (0 : ℝ) < 2 * (D.h : ℝ) + 1 := by positivity
  have hlam_le : outerMacroOldName D cert hmst e hm ≤
      (2 * (D.h : ℝ) + 1) * (outerPrunedGraph D cert hmst).w e' := by
    rw [hsame]
    exact (div_le_iff₀ h2h_pos).mp hb'.2.1 |>.trans (by linarith)
  have hP_pos : (0 : ℝ) < cert.P := lt_of_lt_of_le (by norm_num) cert.P_ge_one
  refine ⟨hpos, hle, ?_⟩
  rw [hdef, ← he'_eq]
  have h1 : (outerPrunedGraph D cert hmst).w e <
      2 * cert.P * outerMacroOldName D cert hmst e hm := hb.2.2
  have h2 : 2 * cert.P * outerMacroOldName D cert hmst e hm ≤
      2 * cert.P * ((2 * (D.h : ℝ) + 1) * (outerPrunedGraph D cert hmst).w e') :=
    mul_le_mul_of_nonneg_left hlam_le (by positivity)
  linarith

/-- Alignment factor `F_nat`: least power of two strictly larger than
`2 * ⌈P⌉ * (2h + 1) * (8 * 16^2 * h)^2`. -/
noncomputable def outerFNat : ℕ :=
  2 ^ Nat.clog 2 (2 * cert.pCeil * (2 * D.h + 1) * (8 * 16 ^ 2 * D.h) ^ 2 + 1)

/-- Mathematical ceiling occurs only in this specification of the stored register. -/
theorem outerFNat_eq_ceil : outerFNat D cert =
    2 ^ Nat.clog 2 (2 * Nat.ceil cert.P * (2 * D.h + 1) * (8 * 16 ^ 2 * D.h) ^ 2 + 1) := by
  simp only [outerFNat, cert.pCeil_eq]

/-- Real alignment factor `F > 2 * P * (2h + 1) * (8 * 16^2 * h)^2`. -/
noncomputable def outerF : ℝ := (outerFNat D cert : ℝ)

theorem outerF_gt_product :
    2 * cert.P * (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 < outerF D cert := by
  have hpow : 2 * Nat.ceil cert.P * (2 * D.h + 1) * (8 * 16 ^ 2 * D.h) ^ 2 + 1 ≤
      outerFNat D cert := by
    rw [outerFNat_eq_ceil]
    exact Nat.le_pow_clog (by norm_num) _
  have hcast : ((2 * Nat.ceil cert.P * (2 * D.h + 1) * (8 * 16 ^ 2 * D.h) ^ 2 + 1 : ℕ) : ℝ) ≤
      outerF D cert := by
    unfold outerF; exact_mod_cast hpow
  have hceil : cert.P ≤ (Nat.ceil cert.P : ℝ) := Nat.le_ceil cert.P
  have h1 : 2 * cert.P * (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 ≤
      2 * (Nat.ceil cert.P : ℝ) * (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 := by positivity
    nlinarith
  push_cast at hcast
  linarith

theorem outerF_ge_two : (2 : ℝ) ≤ outerF D cert := by
  have h1 := outerF_gt_product D cert
  have hP : (1 : ℝ) ≤ cert.P := cert.P_ge_one
  have hh : (2 : ℝ) ≤ (D.h : ℝ) := by
    have : 1 ≤ b := D.hb
    unfold OwnerDecomp.h; exact_mod_cast (by omega : 2 ≤ b + 1)
  have h2 : (2 : ℝ) ≤ 2 * cert.P * (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 := by
    have ha : (2 : ℝ) ≤ 2 * cert.P := by linarith
    have hb' : (1 : ℝ) ≤ 2 * (D.h : ℝ) + 1 := by linarith
    have hc0 : (1 : ℝ) ≤ 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) := by linarith
    have hc : (1 : ℝ) ≤ (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 := by nlinarith
    have hab : (2 : ℝ) ≤ 2 * cert.P * (2 * (D.h : ℝ) + 1) := by nlinarith
    nlinarith
  linarith

theorem outerF_pos : 0 < outerF D cert := by linarith [outerF_ge_two D cert]

theorem outerF_le_upper :
    outerF D cert ≤
      4 * (cert.P + 1) * (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 + 4 := by
  set M := 2 * Nat.ceil cert.P * (2 * D.h + 1) * (8 * 16 ^ 2 * D.h) ^ 2 + 1
  have hMgt1 : 1 < M := by
    have hP1 : 1 ≤ Nat.ceil cert.P :=
      Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one cert.P_ge_one)
    have hh2 : 2 ≤ D.h := by unfold OwnerDecomp.h; have := D.hb; omega
    have hprod : 2 * 1 * (2 * 2 + 1) * (8 * 16 ^ 2 * 2) ^ 2 ≤
        2 * Nat.ceil cert.P * (2 * D.h + 1) * (8 * 16 ^ 2 * D.h) ^ 2 := by
      gcongr
    omega
  have hle : outerFNat D cert ≤ 2 * M := by
    rw [outerFNat_eq_ceil]
    change 2 ^ Nat.clog 2 M ≤ 2 * M
    have hlog_pos : 1 ≤ Nat.clog 2 M := Nat.clog_pos (by norm_num) hMgt1
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M := Nat.pow_pred_clog_lt_self (by norm_num) hMgt1
    have h2 : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
      conv_lhs => rw [show Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 by omega, pow_succ]
      ring
    omega
  have hcast : outerF D cert ≤ ((2 * M : ℕ) : ℝ) := by unfold outerF; exact_mod_cast hle
  have hPnn : 0 ≤ cert.P := by linarith [cert.P_ge_one]
  have hceil : (Nat.ceil cert.P : ℝ) ≤ cert.P + 1 := (Nat.ceil_lt_add_one hPnn).le
  have hnn : (0 : ℝ) ≤ (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 := by positivity
  simp only [M, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one] at hcast
  nlinarith

theorem outer_bottleneck_ratio_lt_F :
    4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * (2 * cert.P * (2 * (D.h : ℝ) + 1)) < outerF D cert := by
  have hF := outerF_gt_product D cert
  have hh : (2 : ℝ) ≤ (D.h : ℝ) := by unfold OwnerDecomp.h; have := D.hb; exact_mod_cast (by omega : 2 ≤ b + 1)
  have hP : (1 : ℝ) ≤ cert.P := cert.P_ge_one
  have h1 : 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) ≤ (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 := by nlinarith
  have h2 : 0 ≤ 2 * cert.P * (2 * (D.h : ℝ) + 1) := by positivity
  nlinarith

theorem outer_edge_ratio_lt_F :
    8 * (16 : ℝ) ^ 2 * (D.h : ℝ) < outerF D cert := by
  have hF := outerF_gt_product D cert
  have hh : (2 : ℝ) ≤ (D.h : ℝ) := by unfold OwnerDecomp.h; have := D.hb; exact_mod_cast (by omega : 2 ≤ b + 1)
  have hP : (1 : ℝ) ≤ cert.P := cert.P_ge_one
  have h1 : (1 : ℝ) ≤ 2 * cert.P * (2 * (D.h : ℝ) + 1) := by nlinarith
  have h2 : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) ≤ (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 := by nlinarith
  nlinarith

/-- A macro edge attaining `B_0 z` names `z`: if `augB_0 z = b0`, `augTheta z = th` and the
macro edge `e` has weight `b0`, then its compressed name `a` satisfies `a ≤ th < outerF * a`. -/
theorem compressedName_bounds_of_base_witness {z : AugState D cert hmst} {th b0 : ℝ}
    (hth : augTheta D cert hmst z = (th : WithTop ℝ))
    (hb0_eq : augB_0 D cert hmst z = (b0 : WithTop ℝ))
    (e : Fin (outerPrunedGraph D cert hmst).m)
    (hm : (outerRadialParams D cert hmst).isMacro e = true)
    (hwe : (outerPrunedGraph D cert hmst).w e = b0) :
    outerMacroName D cert hmst e hm ≤ th ∧
      th < outerF D cert * outerMacroName D cert hmst e hm := by
  obtain ⟨_, hb0_le_th, hth_le⟩ := (outer_bottleneck D cert hmst z).2 b0 th hb0_eq hth
  obtain ⟨ha_pos, ha_le, hw_le⟩ := outerMacroName_bounds D cert hmst e hm
  rw [hwe] at ha_le hw_le
  refine ⟨ha_le.trans hb0_le_th, ?_⟩
  have hrat := outer_bottleneck_ratio_lt_F D cert
  have h1 : th ≤ 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * (2 * cert.P * (2 * (D.h : ℝ) + 1)) *
      outerMacroName D cert hmst e hm := by
    have hmul : 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * b0 ≤
        4 * (16 : ℝ) ^ 2 * (D.h : ℝ) *
          (2 * cert.P * (2 * (D.h : ℝ) + 1) * outerMacroName D cert hmst e hm) :=
      mul_le_mul_of_nonneg_left hw_le (by positivity)
    linarith
  nlinarith

/-- For any state `z` with finite `augTheta z = th`, there exists a macro edge `e` of
`outerPrunedGraph` whose compressed name `a = outerMacroName e` satisfies
`a ≤ th < outerF * a`. -/
theorem exists_compressedName_for_augTheta {z : AugState D cert hmst} {th : ℝ}
    (hth : augTheta D cert hmst z = (th : WithTop ℝ)) :
    ∃ (e : Fin (outerPrunedGraph D cert hmst).m)
      (hm : (outerRadialParams D cert hmst).isMacro e = true),
      outerMacroName D cert hmst e hm ≤ th ∧
      th < outerF D cert * outerMacroName D cert hmst e hm := by
  have hb0_lt : augB_0 D cert hmst z < ⊤ :=
    (outer_bottleneck D cert hmst z).1.mpr (by rw [hth]; exact WithTop.coe_lt_top th)
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hb0_lt)
  have hb0_eq : augB_0 D cert hmst z = (b0 : WithTop ℝ) := hb0.symm
  -- `b0 = max (augI_0 z) (augO_0 z)` is attained by either `augI_0` or `augO_0`.
  have hb0_att : ∃ (e : Fin (outerPrunedGraph D cert hmst).m),
      (outerRadialParams D cert hmst).isMacro e = true ∧
      (outerPrunedGraph D cert hmst).w e = b0 := by
    rcases le_total (augI_0 D cert hmst z) (augO_0 D cert hmst z) with hIO | hOI
    · have hO_eq : augO_0 D cert hmst z = (b0 : WithTop ℝ) := by
        rw [← hb0_eq]; unfold augB_0; rw [max_eq_right hIO]
      obtain ⟨e, _, _, hm, _, hw⟩ := augO_0_attained D cert hmst hO_eq
      exact ⟨e, hm.1, hw⟩
    · have hI_eq : augI_0 D cert hmst z = (b0 : WithTop ℝ) := by
        rw [← hb0_eq]; unfold augB_0; rw [max_eq_left hOI]
      obtain ⟨e, _, _, hm, _, hw⟩ := augI_0_attained D cert hmst hI_eq
      exact ⟨e, hm.1, hw⟩
  obtain ⟨e, hm, hwe⟩ := hb0_att
  exact ⟨e, hm, compressedName_bounds_of_base_witness D cert hmst hth hb0_eq e hm hwe⟩

/-! ### Ordinary Block Invariants, Scale `s_U`, and Intrastate Weight Bound -/

/-- Every state in a nonsingleton ordinary block `B` of `outerRadialParams` has positive `J`
(hence is a non-pivot with `D.r > 0`), and `statePhys` is injective on `B`. -/
theorem outer_block_invariants {x y : StateVertex (outerRadialParams D cert hmst)}
    (hblk : (outerRadialParams D cert hmst).blockOf x = (outerRadialParams D cert hmst).blockOf y) :
    (outerRadialParams D cert hmst).stateIsInward x = (outerRadialParams D cert hmst).stateIsInward y ∧
    (outerRadialParams D cert hmst).stateShell x = (outerRadialParams D cert hmst).stateShell y ∧
    (outerRadialParams D cert hmst).compAnchor ((outerRadialParams D cert hmst).statePhys x) =
      (outerRadialParams D cert hmst).compAnchor ((outerRadialParams D cert hmst).statePhys y) ∧
    (outerRadialParams D cert hmst).stateBottom x = (outerRadialParams D cert hmst).stateBottom y ∧
    ((outerRadialParams D cert hmst).coord ((outerRadialParams D cert hmst).statePhys x) = 0 → x = y) := by
  let P := outerRadialParams D cert hmst
  have hin : P.InSameBlock x y := (P.blockOf_eq_iff x y).mp hblk
  clear hblk
  induction hin with
  | refl => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | @tail a c _ hstep ih =>
    obtain ⟨i, harc⟩ := hstep
    have hanc := P.compAnchor_eq_of_nearEdge harc.1 harc.2.1
    have hph : P.stateIsInward a = P.stateIsInward c ∧ P.stateShell a = P.stateShell c := by
      rcases harc.2.2 with ⟨ha, hc, hs⟩ | ⟨ha, hc, hs⟩
      · exact ⟨ha.trans hc.symm, hs⟩
      · have hai : P.stateIsInward a = false := by
          cases hk : a.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at ha ⊢
        have hci : P.stateIsInward c = false := by
          cases hk : c.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hc ⊢
        exact ⟨hai.trans hci.symm, hs⟩
    have hbot : P.stateBottom a = P.stateBottom c := by
      unfold RadialParams.stateBottom
      change P.compAnchor (P.statePhys a) * _ = P.compAnchor (P.statePhys c) * _
      rw [hanc, hph.2]
    have hne := (P.isNearRadial_iff i).mp harc.1
    have hpos_a : 0 < P.coord (P.statePhys a) := by
      rcases harc.2.1 with ⟨hu, _⟩ | ⟨_, hv⟩
      · rw [← hu]; exact hne.2.1
      · rw [← hv]; exact hne.2.2.1
    have hpos_x : 0 < P.coord (P.statePhys x) := by
      by_contra hle; push Not at hle
      have hx0 : P.coord (P.statePhys x) = 0 := le_antisymm hle (P.coord_nonneg _)
      have hxa : x = a := ih.2.2.2.2 hx0
      rw [← hxa] at hpos_a; linarith
    exact ⟨ih.1.trans hph.1, ih.2.1.trans hph.2, ih.2.2.1.trans hanc, ih.2.2.2.1.trans hbot,
      fun hx0 => absurd hx0 (ne_of_gt hpos_x)⟩

theorem outer_block_statePhys_inj {x y : StateVertex (outerRadialParams D cert hmst)}
    (hblk : (outerRadialParams D cert hmst).blockOf x = (outerRadialParams D cert hmst).blockOf y)
    (hphys : (outerRadialParams D cert hmst).statePhys x = (outerRadialParams D cert hmst).statePhys y) :
    x = y := by
  obtain ⟨hin, hsh, _, _, _⟩ := outer_block_invariants D cert hmst hblk
  apply Subtype.ext; apply Prod.ext; exact hphys
  rcases x with ⟨⟨vx, kx⟩, hvx⟩
  rcases y with ⟨⟨vy, ky⟩, hvy⟩
  change vx = vy at hphys; subst hphys
  simp only [stateIsInward, stateShell, CopyKind.isInward] at hin hsh
  cases kx <;> cases ky <;> simp_all
  · have h1 : 1 ≤ (outerRadialParams D cert hmst).nativeShell vx := by
      classical simp [isValidCopy] at hvy; exact hvy.2
    omega
  · have h1 : 1 ≤ (outerRadialParams D cert hmst).nativeShell vx := by
      classical simp [isValidCopy] at hvx; exact hvx.2
    omega

theorem outer_nonsingleton_block_pos {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    {z : StateVertex (outerRadialParams D cert hmst)}
    (hz : (outerRadialParams D cert hmst).blockOf z = B) :
    0 < D.r ((outerRadialParams D cert hmst).statePhys z) ∧
    0 < (outerRadialParams D cert hmst).coord ((outerRadialParams D cert hmst).statePhys z) := by
  let P := outerRadialParams D cert hmst
  have hcard : 1 < (blockStates P B).card := by
    have : (blockStates P B).card = blockSize (outerRadialParams D cert hmst) B := rfl
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hxz : P.blockOf z = P.blockOf x := hz.trans (Finset.mem_filter.mp hx).2.symm
  have hyz : P.blockOf z = P.blockOf y := hz.trans (Finset.mem_filter.mp hy).2.symm
  have hJpos : 0 < P.coord (P.statePhys z) := by
    by_contra hle; push Not at hle
    have hz0 : P.coord (P.statePhys z) = 0 := le_antisymm hle (P.coord_nonneg _)
    have h1 := (outer_block_invariants D cert hmst hxz).2.2.2.2 hz0
    have h2 := (outer_block_invariants D cert hmst hyz).2.2.2.2 hz0
    exact hxy (h1.symm.trans h2)
  have hnotA : P.statePhys z ∉ D.A := by
    intro hmA
    have h0 : J D cert (P.statePhys z) = 0 := J_eq_zero_of_mem_A D cert hmA
    change 0 < J D cert (P.statePhys z) at hJpos
    linarith
  have hrpos : 0 < D.r (P.statePhys z) := by
    have hnn := D.r_nonneg (P.statePhys z)
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exact absurd ((D.r_eq_zero_iff _).mp heq.symm) hnotA
  exact ⟨hrpos, hJpos⟩

/-- Block scale `s_U = min_{z ∈ U} r_z` for an ordinary block `B`. -/
noncomputable def outerBlockScale (B : Fin (outerRadialParams D cert hmst).numBlocks) : ℝ :=
  ((blockStates (outerRadialParams D cert hmst) B).image
    (fun z => D.r ((outerRadialParams D cert hmst).statePhys z))).min'
    ((blockStates_nonempty (outerRadialParams D cert hmst) B).image _)

theorem outerBlockScale_le {B : Fin (outerRadialParams D cert hmst).numBlocks}
    {z : StateVertex (outerRadialParams D cert hmst)}
    (hz : (outerRadialParams D cert hmst).blockOf z = B) :
    outerBlockScale D cert hmst B ≤ D.r ((outerRadialParams D cert hmst).statePhys z) := by
  unfold outerBlockScale
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp [blockStates, hz]))

theorem outerBlockScale_attained (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    ∃ z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z = B ∧
      D.r ((outerRadialParams D cert hmst).statePhys z) = outerBlockScale D cert hmst B := by
  have hm := Finset.min'_mem
    ((blockStates (outerRadialParams D cert hmst) B).image
      (fun z => D.r ((outerRadialParams D cert hmst).statePhys z)))
    ((blockStates_nonempty (outerRadialParams D cert hmst) B).image _)
  obtain ⟨z, hz, hrz⟩ := Finset.mem_image.mp hm
  exact ⟨z, (Finset.mem_filter.mp hz).2, hrz⟩

theorem outerBlockScale_pos {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) :
    0 < outerBlockScale D cert hmst B := by
  obtain ⟨z, hzB, hrz⟩ := outerBlockScale_attained D cert hmst B
  rw [← hrz]
  exact (outer_nonsingleton_block_pos D cert hmst hns hzB).1

/-- Every state in a positive ordinary block `B` has `J ≤ 16^2 * J(z₀)` for any `z₀ ∈ B`,
and therefore every intrastate edge inside `B` has weight `≤ 4 * 16^2 * D.h * outerBlockScale B`. -/
theorem outer_block_J_le_of_sameBlock {x y : StateVertex (outerRadialParams D cert hmst)}
    (hblk : (outerRadialParams D cert hmst).blockOf x = (outerRadialParams D cert hmst).blockOf y)
    (hxpos : 0 < (outerRadialParams D cert hmst).coord ((outerRadialParams D cert hmst).statePhys x)) :
    J D cert ((outerRadialParams D cert hmst).statePhys y) ≤
      (16 : ℝ) ^ 2 * J D cert ((outerRadialParams D cert hmst).statePhys x) := by
  let P := outerRadialParams D cert hmst
  have hinv := outer_block_invariants D cert hmst hblk
  have hypos : 0 < P.coord (P.statePhys y) := by
    by_contra hle; push Not at hle
    have hy0 : P.coord (P.statePhys y) = 0 := le_antisymm hle (P.coord_nonneg _)
    have hxy := (outer_block_invariants D cert hmst hblk.symm).2.2.2.2 hy0
    rw [hxy] at hy0; linarith
  have hbot : P.stateBottom x = P.stateBottom y := hinv.2.2.2.1
  have hK : P.K = 16 := rfl
  cases hdir : P.stateIsInward x with
  | true =>
    have hdir_y : P.stateIsInward y = true := hinv.1.symm.trans hdir
    have hbx := P.inward_state_bounds hxpos hdir
    have hby := P.inward_state_bounds hypos hdir_y
    rw [hK] at hbx hby
    rw [← hbot] at hby
    change P.coord (P.statePhys y) ≤ (16 : ℝ) ^ 2 * P.coord (P.statePhys x)
    have h1 : P.coord (P.statePhys y) < (16 : ℝ) ^ 2 * P.stateBottom x := by simpa using hby.2
    have h2 : P.stateBottom x ≤ P.coord (P.statePhys x) := hbx.1
    nlinarith
  | false =>
    have hdir_y : P.stateIsInward y = false := hinv.1.symm.trans hdir
    have hout_x : P.stateIsOutward x = true := by
      cases hk : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hdir ⊢
    have hout_y : P.stateIsOutward y = true := by
      cases hk : y.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hdir_y ⊢
    have hbx := P.outward_state_bounds hxpos hout_x
    have hby := P.outward_state_bounds hypos hout_y
    rw [hK] at hbx hby
    rw [← hbot] at hby
    change P.coord (P.statePhys y) ≤ (16 : ℝ) ^ 2 * P.coord (P.statePhys x)
    have h1 : P.coord (P.statePhys y) < (16 : ℝ) * P.stateBottom x := by simpa using hby.2
    have h2 : P.stateBottom x ≤ (16 : ℝ) * P.coord (P.statePhys x) := by simpa using hbx.1
    nlinarith

theorem outer_block_intrastate_edge_le {B : Fin (outerRadialParams D cert hmst).numBlocks}
    {x y : StateVertex (outerRadialParams D cert hmst)}
    {i : Fin (outerPrunedGraph D cert hmst).m}
    (hx : (outerRadialParams D cert hmst).blockOf x = B)
    (harc : (outerRadialParams D cert hmst).HasArc x y (.intrastate i)) :
    (outerPrunedGraph D cert hmst).w i ≤
      4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B := by
  let P := outerRadialParams D cert hmst
  have hy : P.blockOf y = B :=
    ((P.blockOf_eq_iff x y).mpr (Relation.ReflTransGen.single ⟨i, harc⟩)).symm.trans hx
  obtain ⟨z0, hz0B, hrz0⟩ := outerBlockScale_attained D cert hmst B
  have hstep : (outerPrunedGraph D cert hmst).toMultigraph.EdgeStep
      (P.statePhys x) (P.statePhys y) i := harc.2.1
  have hne := (P.isNearRadial_iff i).mp harc.1
  have hrad : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true := by
    have hnm : P.isMacro i = false := hne.1
    unfold isOuterRadial; simp [P, outerRadialParams] at hnm ⊢; exact hnm
  have hxpos : 0 < P.coord (P.statePhys x) := by
    rcases hstep with ⟨hu, _⟩ | ⟨_, hv⟩
    · rw [← hu]; exact hne.2.1
    · rw [← hv]; exact hne.2.2.1
  have hz0pos : 0 < P.coord (P.statePhys z0) := by
    by_contra hle; push Not at hle
    have hz00 : P.coord (P.statePhys z0) = 0 := le_antisymm hle (P.coord_nonneg _)
    have heq := (outer_block_invariants D cert hmst (hz0B.trans hx.symm)).2.2.2.2 hz00
    rw [heq] at hz00; linarith
  have hJx := outer_block_J_le_of_sameBlock D cert hmst (hz0B.trans hx.symm) hz0pos
  have hJy := outer_block_J_le_of_sameBlock D cert hmst (hz0B.trans hy.symm) hz0pos
  have hJz0 : J D cert (P.statePhys z0) ≤ (D.h : ℝ) * outerBlockScale D cert hmst B := by
    rw [← hrz0]
    exact (J_sandwich D cert hmst (P.statePhys z0)).2.1.trans
      (J_sandwich D cert hmst (P.statePhys z0)).2.2
  have hw_le := surviving_radial_weight_le D cert hmst (i := i) hrad
  have hsum_eq : J D cert ((outerPrunedGraph D cert hmst).u i) +
      J D cert ((outerPrunedGraph D cert hmst).v i) =
      J D cert (P.statePhys x) + J D cert (P.statePhys y) := by
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  rw [hsum_eq] at hw_le
  linarith

/-- Every edge of `blockMultigraph (outerRadialParams D cert hmst) B` has weight
`≤ 4 * 16^2 * D.h * outerBlockScale B`. -/
theorem outer_blockMultigraph_edge_le (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    (blockMultigraph (outerRadialParams D cert hmst) B).w e ≤
      4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B := by
  let P := outerRadialParams D cert hmst
  let t := (blockEdgeList P B)[e.val]'e.isLt
  have hmem : t ∈ blockEdgeList P B := List.getElem_mem e.isLt
  let ia := t.1
  let ib := t.2.1
  let i := t.2.2
  have harc := (mem_blockEdgeList P B ia ib i).mp hmem
  have heq : (ia,ib,i) = t := rfl
  have hw : (blockMultigraph P B).w e = (outerPrunedGraph D cert hmst).w i := by
    change (outerPrunedGraph D cert hmst).w t.2.2 = _
    rw [← heq]
  rw [hw]
  exact outer_block_intrastate_edge_le D cert hmst (blockStateEquiv P B ia).2 harc

end OuterScales

/-! ## Section 2a: Join Monotonicity and Subthreshold Atom Specification -/

section OuterAtoms

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Monotonicity of `OuterJoinEdge` under predicate implication. -/
theorem outerJoinEdge_mono {P1 P2 : ℝ → Prop} (h12 : ∀ a, P1 a → P2 a)
    {a c : OuterJoinVertex D cert hmst} (h : OuterJoinEdge D cert hmst P1 a c) :
    OuterJoinEdge D cert hmst P2 a c := by
  cases a with
  | inl za =>
    cases c with
    | inl zc =>
      cases za <;> cases zc <;> simp only [OuterJoinEdge] at h ⊢
      obtain ⟨w, hbm, hw⟩ := h; exact ⟨w, hbm, h12 w hw⟩
    | inr p =>
      simp only [OuterJoinEdge] at h ⊢
      obtain ⟨ho, th, hth, h1⟩ := h; exact ⟨ho, th, hth, h12 th h1⟩
  | inr p =>
    cases c with
    | inl zc =>
      simp only [OuterJoinEdge] at h ⊢
      obtain ⟨ho, th, hth, h1⟩ := h; exact ⟨ho, th, hth, h12 th h1⟩
    | inr q =>
      simp only [OuterJoinEdge] at h ⊢
      obtain ⟨e, he, h1, hor⟩ := h; exact ⟨e, he, h12 _ h1, hor⟩

/-- Monotonicity of `Relation.ReflTransGen (OuterJoinEdge ...)` under predicate implication. -/
theorem outerJoinConnected_mono {P1 P2 : ℝ → Prop} (h12 : ∀ a, P1 a → P2 a)
    {a c : OuterJoinVertex D cert hmst}
    (h : Relation.ReflTransGen (OuterJoinEdge D cert hmst P1) a c) :
    Relation.ReflTransGen (OuterJoinEdge D cert hmst P2) a c := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (outerJoinEdge_mono D cert hmst h12 hst)

/-- Symmetry of `Relation.ReflTransGen (OuterJoinEdge ...)`. -/
theorem outerJoinConnected_symm {leW : ℝ → Prop} {a c : OuterJoinVertex D cert hmst}
    (h : Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) a c) :
    Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) c a := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (outerJoinEdge_symm D cert hmst hst) ih

/-- In `OuterJoinConnected`, if a threshold predicate `leW` rejects every `augTheta` join of
states inside an ordinary block `B`, then any `OuterJoinConnected` path starting in `B` stays
inside `B` (and uses only block MST edges of `B`). -/
theorem outerJoinConnected_block_isol {leW : ℝ → Prop}
    {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hnoJoin : ∀ z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z = B →
      ∀ th : ℝ, augTheta D cert hmst (.ord z) = (th : WithTop ℝ) → ¬ leW th)
    {x : StateVertex (outerRadialParams D cert hmst)}
    (hxB : (outerRadialParams D cert hmst).blockOf x = B)
    {y : AugState D cert hmst}
    (hconn : OuterJoinConnected D cert hmst leW (.ord x) y) :
    ∃ oy : StateVertex (outerRadialParams D cert hmst),
      y = .ord oy ∧ (outerRadialParams D cert hmst).blockOf oy = B := by
  let P := outerRadialParams D cert hmst
  have hgen : ∀ v : OuterJoinVertex D cert hmst,
      Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) (.inl (.ord x)) v →
      ∃ oy : StateVertex P, v = .inl (.ord oy) ∧ P.blockOf oy = B := by
    intro v hv
    induction hv with
    | refl => exact ⟨x, rfl, hxB⟩
    | @tail a c _ hstep ih =>
      obtain ⟨oa, rfl, hoaB⟩ := ih
      cases c with
      | inl zc =>
        cases zc with
        | ord oc =>
          obtain ⟨w, hbm, _⟩ := hstep
          obtain ⟨i, harc, _⟩ := hasArc_of_isBlockMSTEdge P hbm
          have hsame : P.blockOf oa = P.blockOf oc :=
            (P.blockOf_eq_iff oa oc).mpr (Relation.ReflTransGen.single ⟨i, harc⟩)
          exact ⟨oc, rfl, hsame.symm.trans hoaB⟩
        | treeIn _ => simp [OuterJoinEdge] at hstep
        | treeOut _ => simp [OuterJoinEdge] at hstep
      | inr p =>
        obtain ⟨_, th, hth, hlw⟩ := hstep
        exact absurd hlw (hnoJoin oa hoaB th hth)
  obtain ⟨oy, hy, hoyB⟩ := hgen (.inl y) hconn
  cases hy
  exact ⟨oy, rfl, hoyB⟩

/-- In a nonsingleton positive ordinary block `B` with cutoff `t_B ≤ outerBlockScale B`,
NO state in `B` has a finite `augTheta < t_B`. -/
theorem outer_no_join_below_cutoff {B : Fin (outerRadialParams D cert hmst).numBlocks}
    {tB : ℝ} (htB : tB ≤ outerBlockScale D cert hmst B)
    {z : StateVertex (outerRadialParams D cert hmst)}
    (hzB : (outerRadialParams D cert hmst).blockOf z = B)
    {th : ℝ} (hth : augTheta D cert hmst (.ord z) = (th : WithTop ℝ)) :
    ¬ (th < tB) := by
  intro hlt
  have hb0_lt := (outer_bottleneck D cert hmst (.ord z)).1.mpr (by rw [hth]; exact WithTop.coe_lt_top th)
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hb0_lt)
  have hr_le := ((outer_bottleneck D cert hmst (.ord z)).2 b0 th hb0.symm hth).1
  have hs_le := outerBlockScale_le D cert hmst hzB
  change D.r ((outerRadialParams D cert hmst).statePhys z) ≤ th at hr_le
  linarith

/-- **Lemma 8.4 (`lem:outercost`), Part 3 — Subthreshold Atom Properties**:
If `B` is a nonsingleton positive ordinary block with cutoff `t_B ≤ s_B`, and `x, y` are states
in `B` connected in `OuterJoinConnected D cert hmst (· < t_B)`, then:
1. Every state reachable from `.ord x` under `OuterJoinConnected (· < t_B)` is an ordinary state
   in `B` with the SAME owner, SAME `D.r`, and lies in the SAME pivot-deleted component of `T - A`.
2. The set of all such states has cardinality `< b`. -/
theorem outer_subthreshold_atom_spec {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    {tB : ℝ} (htB : tB ≤ outerBlockScale D cert hmst B)
    {x : StateVertex (outerRadialParams D cert hmst)}
    (hxB : (outerRadialParams D cert hmst).blockOf x = B) :
    let P := outerRadialParams D cert hmst
    let Y : Finset (AugState D cert hmst) :=
      Finset.univ.filter fun y => OuterJoinConnected D cert hmst (· < tB) (.ord x) y
    (∀ y ∈ Y, ∃ oy : StateVertex P, y = .ord oy ∧ P.blockOf oy = B) ∧
    (∀ y ∈ Y, D.owner (augPhys D cert hmst y) = D.owner (P.statePhys x)) ∧
    (∀ y ∈ Y, D.r (augPhys D cert hmst y) = D.r (P.statePhys x)) ∧
    (∀ y ∈ Y, augPhys D cert hmst y ∈ pivotDeletedComp G T D.A (P.statePhys x)) ∧
    Y.card < b := by
  classical
  let P := outerRadialParams D cert hmst
  let Y : Finset (AugState D cert hmst) :=
    Finset.univ.filter fun y => OuterJoinConnected D cert hmst (· < tB) (.ord x) y
  have hY_blk : ∀ y ∈ Y, ∃ oy : StateVertex P, y = .ord oy ∧ P.blockOf oy = B := fun y hy =>
    outerJoinConnected_block_isol D cert hmst
      (fun z hzB th hth => outer_no_join_below_cutoff D cert hmst htB hzB hth)
      hxB (Finset.mem_filter.mp hy).2
  have hx_notA : P.statePhys x ∉ D.A := by
    have hrpos := (outer_nonsingleton_block_pos D cert hmst hns hxB).1
    intro hm; rw [(D.r_eq_zero_iff _).mpr hm] at hrpos; linarith
  -- Along any `< tB` join path starting at `.ord x`, every step is a block MST edge of `B`
  -- of weight `< tB ≤ s_B ≤ min(r_a, r_c)`, hence preserves owner, `D.r`, and `pivotDeletedComp`!
  have hpdc_iff : ∀ a c : Fin G.n,
      c ∈ pivotDeletedComp G T D.A a ↔ ∀ z ∈ (treePath T a c).support, z ∉ D.A := fun a c => by
    unfold pivotDeletedComp SamePivotDeletedComp; simp
  have hinv : ∀ v : OuterJoinVertex D cert hmst,
      Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < tB)) (.inl (.ord x)) v →
      ∃ ov : StateVertex P, v = .inl (.ord ov) ∧ P.blockOf ov = B ∧
        D.owner (P.statePhys ov) = D.owner (P.statePhys x) ∧
        D.r (P.statePhys ov) = D.r (P.statePhys x) ∧
        P.statePhys ov ∈ pivotDeletedComp G T D.A (P.statePhys x) := by
    intro v hv
    induction hv with
    | refl =>
      refine ⟨x, rfl, hxB, rfl, rfl, (hpdc_iff _ _).mpr fun w hw => ?_⟩
      rw [treePath_self T (P.statePhys x)] at hw
      have h1 : w ∈ ([P.statePhys x] : List (Fin G.n)) := by simpa [Multigraph.Walk.support] using hw
      exact (List.mem_singleton.mp h1) ▸ hx_notA
    | @tail a c _ hstep ih =>
      obtain ⟨oa, rfl, hoaB, hoa_own, hoa_r, hoa_comp⟩ := ih
      cases c with
      | inr p =>
        obtain ⟨_, th, hth, hlt⟩ := hstep
        exact absurd hlt (outer_no_join_below_cutoff D cert hmst htB hoaB hth)
      | inl zc =>
        cases zc with
        | treeIn _ => simp [OuterJoinEdge] at hstep
        | treeOut _ => simp [OuterJoinEdge] at hstep
        | ord oc =>
          obtain ⟨w, hbm, hw_lt⟩ := hstep
          obtain ⟨i, harc_i, hwi_eq⟩ := hasArc_of_isBlockMSTEdge P hbm
          have hocB : P.blockOf oc = B :=
            ((P.blockOf_eq_iff oa oc).mpr (Relation.ReflTransGen.single ⟨i, harc_i⟩)).symm.trans hoaB
          have hstep_phys : G.toMultigraph.EdgeStep (P.statePhys oa) (P.statePhys oc)
              (outerPrunedOrigEdge D cert i) := harc_i.2.1
          have hwi : G.w (outerPrunedOrigEdge D cert i) = w := hwi_eq
          have hra_ge : tB ≤ D.r (P.statePhys oa) := htB.trans (outerBlockScale_le D cert hmst hoaB)
          have hrc_ge : tB ≤ D.r (P.statePhys oc) := htB.trans (outerBlockScale_le D cert hmst hocB)
          have hlt_a : G.w (outerPrunedOrigEdge D cert i) < D.r (P.statePhys oa) := by linarith
          have hlt_c : G.w (outerPrunedOrigEdge D cert i) < D.r (P.statePhys oc) := by linarith
          -- 1. Same owner:
          have hsame_own : D.owner (P.statePhys oc) = D.owner (P.statePhys oa) := by
            by_contra hne
            have hint := D.intercell_bounds hmst hstep_phys (Ne.symm hne)
            linarith [hint.1]
          -- 2. Same `D.r`:
          have hsame_r : D.r (P.statePhys oc) = D.r (P.statePhys oa) := by
            by_contra hne
            have hdiff := (D.diff_r_bounds hmst hstep_phys (Ne.symm hne)).1
            linarith
          -- 3. Tree path between `oa` and `oc` avoids all pivots `D.A`:
          have hbt_lt : b_T T (P.statePhys oa) (P.statePhys oc) < D.r (P.statePhys oa) :=
            lt_of_le_of_lt (mst_bottleneck_le_edge hmst hstep_phys) hlt_a
          have havoid : ∀ q ∈ (treePath T (P.statePhys oa) (P.statePhys oc)).support, q ∉ D.A := by
            intro q hqmem hq
            have hle1 : D.r (P.statePhys oa) ≤ b_T T (P.statePhys oa) q := D.anypivot (P.statePhys oa) hq
            have hle2 : b_T T (P.statePhys oa) q ≤ b_T T (P.statePhys oa) (P.statePhys oc) :=
              (b_T_le_of_mem_treePath T hqmem).1
            linarith
          have hcomp_oc : P.statePhys oc ∈ pivotDeletedComp G T D.A (P.statePhys x) := by
            have hoa_avoid := (hpdc_iff (P.statePhys x) (P.statePhys oa)).mp hoa_comp
            refine (hpdc_iff (P.statePhys x) (P.statePhys oc)).mpr fun q hq => ?_
            rcases treePath_mem_support_of_append T (P.statePhys x) (P.statePhys oa) (P.statePhys oc) q hq with h1 | h2
            · exact hoa_avoid q h1
            · exact havoid q h2
          exact ⟨oc, rfl, hocB, hsame_own.trans hoa_own, hsame_r.trans hoa_r, hcomp_oc⟩
  have hY_own : ∀ y ∈ Y, D.owner (augPhys D cert hmst y) = D.owner (P.statePhys x) := by
    intro y hy
    obtain ⟨oy, heq, _, hown, _, _⟩ := hinv (.inl y) (Finset.mem_filter.mp hy).2
    cases heq; exact hown
  have hY_r : ∀ y ∈ Y, D.r (augPhys D cert hmst y) = D.r (P.statePhys x) := by
    intro y hy
    obtain ⟨oy, heq, _, _, hr, _⟩ := hinv (.inl y) (Finset.mem_filter.mp hy).2
    cases heq; exact hr
  have hY_comp : ∀ y ∈ Y, augPhys D cert hmst y ∈ pivotDeletedComp G T D.A (P.statePhys x) := by
    intro y hy
    obtain ⟨oy, heq, _, _, _, hcomp⟩ := hinv (.inl y) (Finset.mem_filter.mp hy).2
    cases heq; exact hcomp
  have hY_card : Y.card < b := by
    have hinj : Set.InjOn (augPhys D cert hmst) (Y : Set (AugState D cert hmst)) := by
      intro y1 hy1 y2 hy2 hp
      obtain ⟨oy1, rfl, hB1⟩ := hY_blk y1 hy1
      obtain ⟨oy2, rfl, hB2⟩ := hY_blk y2 hy2
      exact congrArg AugState.ord (outer_block_statePhys_inj D cert hmst (hB1.trans hB2.symm) hp)
    calc Y.card = (Y.image (augPhys D cert hmst)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (pivotDeletedComp G T D.A (P.statePhys x)).card :=
          Finset.card_le_card (fun v hv => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv; exact hY_comp y hy)
      _ < b := D.comp_card_lt (P.statePhys x) hx_notA
  exact ⟨hY_blk, hY_own, hY_r, hY_comp, hY_card⟩


end OuterAtoms

end SSSP.Outer
