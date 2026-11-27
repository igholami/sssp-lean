import SSSP.Local.StateGraphRadialArcs

/-! # Radial state representation: the generic geodesic-lifting theorem. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives

namespace RadialParams

variable {G : PosGraph} (P : RadialParams G)

/-! ### Section 2: Generic Geodesic-Lifting Theorem (`radial_geodesic_lift`) -/

/-- A physical walk uses only radial (`isMacro = false`) edges. -/
def WalkIsRadial : ∀ {x y : Fin G.n}, G.toMultigraph.Walk x y → Prop
  | _, _, .nil _ => True
  | _, _, .cons e _ rest => P.isMacro e = false ∧ WalkIsRadial rest

theorem walkIsRadial_append : ∀ {x y z : Fin G.n}
    (p : G.toMultigraph.Walk x y) (q : G.toMultigraph.Walk y z),
    P.WalkIsRadial (p.append q) ↔ P.WalkIsRadial p ∧ P.WalkIsRadial q
  | _, _, _, .nil _, _ => by simp [Multigraph.Walk.append, WalkIsRadial]
  | _, _, _, .cons _ _ rest, q => by simp [Multigraph.Walk.append, WalkIsRadial, walkIsRadial_append rest q, and_assoc]

/-- Prefix inward oscillation condition on a walk `w`: for every earlier vertex `a` and later
vertex `b` on `w`, `coord b ≤ K * coord a`. -/
def InwardOscBound : ∀ {x y : Fin G.n}, G.toMultigraph.Walk x y → Prop
  | _, _, .nil _ => True
  | x, _, .cons _ _ rest =>
      (∀ z ∈ rest.support, P.coord z ≤ (P.K : ℝ) * P.coord x) ∧ InwardOscBound rest

/-- Suffix outward oscillation condition on a walk `w`: for every earlier vertex `a` and later
vertex `b` on `w`, `coord a ≤ K * coord b`. -/
def OutwardOscBound : ∀ {x y : Fin G.n}, G.toMultigraph.Walk x y → Prop
  | _, _, .nil _ => True
  | x, _, .cons _ _ rest =>
      (∀ z ∈ rest.support, P.coord x ≤ (P.K : ℝ) * P.coord z) ∧ OutwardOscBound rest

/-- **Inward Prefix Lifting**: Any radial walk `w : G.Walk x y` satisfying `InwardOscBound`
lifts to a macro-free state walk from `inNativeState x` to an inward copy of `y` of equal length. -/
theorem lift_inward_prefix {x y : Fin G.n} (w : G.toMultigraph.Walk x y)
    (hrad : P.WalkIsRadial w) (hosc : P.InwardOscBound w) :
    ∃ z : StateVertex P, P.statePhys z = y ∧ P.stateIsInward z = true ∧
      ∃ q : P.StateWalk (P.inNativeState x) z, q.isMacroFree ∧ q.len = w.len := by
  -- Strengthened induction carrying the running minimum shell anchor `s` (`0 < coord s`):
  have hgen : ∀ {a b : Fin G.n} (p : G.toMultigraph.Walk a b),
      P.WalkIsRadial p → P.InwardOscBound p →
      ∀ (za : StateVertex P), P.statePhys za = a → P.stateIsInward za = true →
        (0 < P.coord a → ∃ s : Fin G.n, 0 < P.coord s ∧
          P.compAnchor s = P.compAnchor a ∧ P.nativeShell s = P.stateShell za ∧
          ∀ u ∈ p.support, P.coord u ≤ (P.K : ℝ) * P.coord s) →
        ∃ zb : StateVertex P, P.statePhys zb = b ∧ P.stateIsInward zb = true ∧
          ∃ q : P.StateWalk za zb, q.isMacroFree ∧ q.len = p.len := by
    intro a b p
    induction p with
    | nil a =>
      intro _ _ za hpa hza _
      exact ⟨za, hpa, hza, .nil za, trivial, rfl⟩
    | cons e hstep rest ih =>
      rename_i a₀ a₁ b₀
      intro ⟨he_rad, hrest_rad⟩ ⟨ha0_osc, hrest_osc⟩ za hpa hza hinv
      -- First check `0 < P.coord a₀` (if `coord a₀ = 0`, then `coord a₁ ≤ K * 0 = 0`, contradicting `no_pivot_radial`!):
      have ha0_pos : 0 < P.coord a₀ := by
        by_contra hle
        have h0 : P.coord a₀ = 0 := le_antisymm (not_lt.mp hle) (P.coord_nonneg a₀)
        have h1 : P.coord a₁ = 0 := by
          have := ha0_osc a₁ rest.head_mem_support
          rw [h0, mul_zero] at this
          exact le_antisymm this (P.coord_nonneg a₁)
        have hp0 : a₀ ∈ P.pivots := (P.coord_eq_zero_iff a₀).mp h0
        have hp1 : a₁ ∈ P.pivots := (P.coord_eq_zero_iff a₁).mp h1
        apply P.no_pivot_radial e he_rad
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hp0, hp1⟩
        · exact ⟨hp1, hp0⟩
      obtain ⟨s, hs_pos, hs_anc, hs_sh, hs_bound⟩ := hinv ha0_pos
      -- Case split on `a₁ ∈ pivots` vs near radial vs far positive radial:
      by_cases ha1_piv : a₁ ∈ P.pivots
      · -- Pivot radial arc `za → inNativeState a₁`!
        have hpiv_e : P.isPivotRadial e = true := by
          rw [P.isPivotRadial_iff]
          refine ⟨he_rad, ?_⟩
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ha1_piv; exact Or.inl ha1_piv
        have harc : P.HasArc za (P.inNativeState a₁) (.pivotRadial e) :=
          ⟨hpiv_e, hpa.symm ▸ hstep, Or.inl ⟨hpa.symm ▸ ha0_pos, hza, ha1_piv, rfl⟩⟩
        have hinv_next : 0 < P.coord a₁ → ∃ s' : Fin G.n, 0 < P.coord s' ∧
            P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.inNativeState a₁) ∧
            ∀ u ∈ rest.support, P.coord u ≤ (P.K : ℝ) * P.coord s' := fun hpos =>
          absurd ha1_piv ((P.coord_pos_iff a₁).mp hpos)
        obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
          ih hrest_rad hrest_osc (P.inNativeState a₁) rfl rfl hinv_next
        exact ⟨zb, hpb, hzb, .cons (.pivotRadial e) harc qrest, ⟨rfl, hqmf⟩, by
          simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
      · have ha1_pos : 0 < P.coord a₁ := (P.coord_pos_iff a₁).mpr ha1_piv
        by_cases hnear : P.isNearRadial e = true
        · -- Near radial edge: `compAnchor a₁ = compAnchor a₀ = compAnchor s`, and `nativeShell a₁ ≤ stateShell za + 1`!
          have hanc01 : P.compAnchor a₀ = P.compAnchor a₁ := P.compAnchor_eq_of_nearEdge hnear hstep
          have hsh_le : P.nativeShell a₁ ≤ P.stateShell za + 1 := by
            have ⟨hs_lo, hs_hi⟩ := P.nativeShell_spec hs_pos
            have ⟨ha1_lo, _⟩ := P.nativeShell_spec ha1_pos
            have hbound := hs_bound a₁ (List.mem_cons_of_mem _ rest.head_mem_support)
            have ha1_lt : P.coord a₁ < P.compAnchor a₁ * (P.K : ℝ) ^ (P.stateShell za + 2) := by
              rw [← hanc01, ← hs_anc, ← hs_sh, pow_succ]
              have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
              have : (P.K : ℝ) * P.coord s < (P.K : ℝ) * (P.compAnchor s * (P.K : ℝ) ^ (P.nativeShell s + 1)) :=
                mul_lt_mul_of_pos_left hs_hi hKpos
              linarith
            by_contra hgt; push Not at hgt
            have hpow : (P.K : ℝ) ^ (P.stateShell za + 2) ≤ (P.K : ℝ) ^ (P.nativeShell a₁) :=
              pow_le_pow_right₀ (by linarith [P.K_real_ge_two]) (by omega)
            have := mul_le_mul_of_nonneg_left hpow (le_of_lt (P.compAnchor_pos ha1_pos))
            linarith
          by_cases hlt : P.nativeShell a₁ < P.stateShell za
          · -- Inward near transfer `za → inNativeState a₁`!
            have harc : P.HasArc za (P.inNativeState a₁) (.nearTransfer e) :=
              ⟨hnear, hpa.symm ▸ hstep, Or.inl ⟨hza, rfl, hlt⟩⟩
            have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
                P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.inNativeState a₁) ∧
                ∀ u ∈ rest.support, P.coord u ≤ (P.K : ℝ) * P.coord s' := by
              intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
              cases rest with
              | nil _ =>
                simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
                nlinarith [P.K_real_ge_two]
              | cons _ _ r' =>
                simp only [Multigraph.Walk.support, List.mem_cons] at hu
                rcases hu with rfl | hu'
                · nlinarith [P.K_real_ge_two]
                · exact hrest_osc.1 u hu'
            obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
              ih hrest_rad hrest_osc (P.inNativeState a₁) rfl rfl hinv_next
            exact ⟨zb, hpb, hzb, .cons (.nearTransfer e) harc qrest, ⟨rfl, hqmf⟩, by
              simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
          · -- Intrastate near arc `za → z₁` at the SAME shell `stateShell za`!
            have hcases : P.nativeShell a₁ = P.stateShell za ∨ P.nativeShell a₁ = P.stateShell za + 1 := by omega
            obtain ⟨z₁, hz₁_phys, hz₁_in, hz₁_sh⟩ :
                ∃ z₁ : StateVertex P, P.statePhys z₁ = a₁ ∧ P.stateIsInward z₁ = true ∧
                  P.stateShell z₁ = P.stateShell za := by
              rcases hcases with heq | heq
              · exact ⟨P.inNativeState a₁, rfl, rfl, heq⟩
              · exact ⟨P.inLowerState a₁ ha1_pos (by omega), rfl, rfl, by
                  simp [inLowerState, stateShell, heq]⟩
            have harc : P.HasArc za z₁ (.intrastate e) :=
              ⟨hnear, by rw [hpa, hz₁_phys]; exact hstep, Or.inl ⟨hza, hz₁_in, hz₁_sh.symm⟩⟩
            have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
                P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell z₁ ∧
                ∀ u ∈ rest.support, P.coord u ≤ (P.K : ℝ) * P.coord s' := fun _ =>
              ⟨s, hs_pos, hs_anc.trans hanc01, hs_sh.trans hz₁_sh.symm,
                fun u hu => hs_bound u (List.mem_cons_of_mem _ hu)⟩
            obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
              ih hrest_rad hrest_osc z₁ hz₁_phys hz₁_in hinv_next
            exact ⟨zb, hpb, hzb, .cons (.intrastate e) harc qrest, ⟨rfl, hqmf⟩, by
              simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
        · -- Far positive radial edge: `coord a₁ ≤ K * coord a₀ < K^2 * coord a₀`, so MUST be descending (`K^2 * coord a₁ < coord a₀`)!
          have hnearF : P.isNearRadial e = false := Bool.eq_false_iff.mpr hnear
          have hfar : P.isFarPosRadial e = true := by
            classical
            simp only [isFarPosRadial, decide_eq_true_eq, he_rad, hnearF, true_and, and_true]
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨ha0_pos, ha1_pos⟩; exact ⟨ha1_pos, ha0_pos⟩
          have hfar_gt := ((P.isFarPosRadial_iff e).mp hfar).2.2.2
          have hbound01 := ha0_osc a₁ rest.head_mem_support
          have hdesc : (P.K : ℝ) ^ 2 * P.coord a₁ < P.coord a₀ := by
            have hK2 : (P.K : ℝ) < (P.K : ℝ) ^ 2 := by nlinarith [P.K_real_ge_two]
            have hnot_asc : ¬ ((P.K : ℝ) ^ 2 * P.coord a₀ < P.coord a₁) := by nlinarith
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hfar_gt.resolve_right hnot_asc
            · exact hfar_gt.resolve_left hnot_asc
          have harc : P.HasArc za (P.inNativeState a₁) (.farTransfer e) :=
            ⟨hfar, hpa.symm ▸ hstep, Or.inl ⟨hza, rfl, by rw [hpa]; exact hdesc⟩⟩
          have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
              P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.inNativeState a₁) ∧
              ∀ u ∈ rest.support, P.coord u ≤ (P.K : ℝ) * P.coord s' := by
            intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
            cases rest with
            | nil _ =>
              simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
              nlinarith [P.K_real_ge_two]
            | cons _ _ r' =>
              simp only [Multigraph.Walk.support, List.mem_cons] at hu
              rcases hu with rfl | hu'
              · nlinarith [P.K_real_ge_two]
              · exact hrest_osc.1 u hu'
          obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
            ih hrest_rad hrest_osc (P.inNativeState a₁) rfl rfl hinv_next
          exact ⟨zb, hpb, hzb, .cons (.farTransfer e) harc qrest, ⟨rfl, hqmf⟩, by
            simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
  refine hgen w hrad hosc (P.inNativeState x) rfl rfl (fun hx => ⟨x, hx, rfl, rfl, fun u hu => ?_⟩)
  cases w with
  | nil _ =>
    simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
    nlinarith [P.K_real_ge_two]
  | cons _ _ rest =>
    simp only [Multigraph.Walk.support, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · nlinarith [P.K_real_ge_two]
    · exact hosc.1 u hu'

/-- **Outward Suffix Lifting**: Any radial walk `w : G.Walk x y` satisfying `OutwardOscBound`
lifts to a macro-free state walk from `outNativeState x` to an outward copy of `y` of equal length. -/
theorem lift_outward_suffix {x y : Fin G.n} (w : G.toMultigraph.Walk x y)
    (hrad : P.WalkIsRadial w) (hosc : P.OutwardOscBound w) :
    ∃ z : StateVertex P, P.statePhys z = y ∧ P.stateIsOutward z = true ∧
      ∃ q : P.StateWalk (P.outNativeState x) z, q.isMacroFree ∧ q.len = w.len := by
  have hgen : ∀ {a b : Fin G.n} (p : G.toMultigraph.Walk a b),
      P.WalkIsRadial p → P.OutwardOscBound p →
      ∀ (za : StateVertex P), P.statePhys za = a → P.stateIsOutward za = true →
        (a ∈ P.pivots → P.stateKind za = .outNative) →
        (0 < P.coord a → ∃ s : Fin G.n, 0 < P.coord s ∧
          P.compAnchor s = P.compAnchor a ∧ P.nativeShell s = P.stateShell za ∧
          ∀ u ∈ p.support, P.coord s ≤ (P.K : ℝ) * P.coord u) →
        ∃ zb : StateVertex P, P.statePhys zb = b ∧ P.stateIsOutward zb = true ∧
          ∃ q : P.StateWalk za zb, q.isMacroFree ∧ q.len = p.len := by
    intro a b p
    induction p with
    | nil a =>
      intro _ _ za hpa hza _ _
      exact ⟨za, hpa, hza, .nil za, trivial, rfl⟩
    | cons e hstep rest ih =>
      rename_i a₀ a₁ b₀
      intro ⟨he_rad, hrest_rad⟩ ⟨ha0_osc, hrest_osc⟩ za hpa hza hza_piv hinv
      -- Check whether `a₀ ∈ pivots`:
      by_cases ha0_piv : a₀ ∈ P.pivots
      · -- Pivot radial step `outNativeState a₀ → outNativeState a₁`:
        have ha1_notpiv : a₁ ∉ P.pivots := fun ha1p => by
          apply P.no_pivot_radial e he_rad
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨ha0_piv, ha1p⟩; exact ⟨ha1p, ha0_piv⟩
        have ha1_pos : 0 < P.coord a₁ := (P.coord_pos_iff a₁).mpr ha1_notpiv
        have hpiv_e : P.isPivotRadial e = true := by
          rw [P.isPivotRadial_iff]
          refine ⟨he_rad, ?_⟩
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ha0_piv; exact Or.inr ha0_piv
        have harc : P.HasArc za (P.outNativeState a₁) (.pivotRadial e) :=
          ⟨hpiv_e, hpa.symm ▸ hstep, Or.inr ⟨hpa.symm ▸ ha0_piv, hza_piv ha0_piv, ha1_pos, rfl⟩⟩
        have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
            P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.outNativeState a₁) ∧
            ∀ u ∈ rest.support, P.coord s' ≤ (P.K : ℝ) * P.coord u := by
          intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
          cases rest with
          | nil _ =>
            simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
            nlinarith [P.K_real_ge_two]
          | cons _ _ r' =>
            simp only [Multigraph.Walk.support, List.mem_cons] at hu
            rcases hu with rfl | hu'
            · nlinarith [P.K_real_ge_two]
            · exact hrest_osc.1 u hu'
        obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
          ih hrest_rad hrest_osc (P.outNativeState a₁) rfl rfl (fun _ => rfl) hinv_next
        exact ⟨zb, hpb, hzb, .cons (.pivotRadial e) harc qrest, ⟨rfl, hqmf⟩, by
          simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
      · have ha0_pos : 0 < P.coord a₀ := (P.coord_pos_iff a₀).mpr ha0_piv
        -- And `0 < P.coord a₁` because `coord a₀ ≤ K * coord a₁`!
        have ha1_pos : 0 < P.coord a₁ := by
          have := ha0_osc a₁ rest.head_mem_support
          have hKpos := P.K_real_pos
          nlinarith
        obtain ⟨s, hs_pos, hs_anc, hs_sh, hs_bound⟩ := hinv ha0_pos
        by_cases hnear : P.isNearRadial e = true
        · have hanc01 : P.compAnchor a₀ = P.compAnchor a₁ := P.compAnchor_eq_of_nearEdge hnear hstep
          -- Show `stateShell za ≤ nativeShell a₁ + 1`:
          have hsh_ge : P.stateShell za ≤ P.nativeShell a₁ + 1 := by
            have ⟨hs_lo, _⟩ := P.nativeShell_spec hs_pos
            have ⟨_, ha1_hi⟩ := P.nativeShell_spec ha1_pos
            have hbound := hs_bound a₁ (List.mem_cons_of_mem _ rest.head_mem_support)
            have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
            have ha1_lt : P.compAnchor a₁ * (P.K : ℝ) ^ (P.stateShell za) <
                P.compAnchor a₁ * (P.K : ℝ) ^ (P.nativeShell a₁ + 2) := by
              rw [← hanc01, ← hs_anc, ← hs_sh]
              have h1 : (P.K : ℝ) * P.coord a₁ < (P.K : ℝ) * (P.compAnchor s * (P.K : ℝ) ^ (P.nativeShell a₁ + 1)) := by
                rw [hs_anc, hanc01]; exact mul_lt_mul_of_pos_left ha1_hi hKpos
              have h2 : (P.K : ℝ) * (P.compAnchor s * (P.K : ℝ) ^ (P.nativeShell a₁ + 1)) =
                  P.compAnchor s * (P.K : ℝ) ^ (P.nativeShell a₁ + 2) := by rw [pow_succ]; ring
              linarith
            by_contra hgt; push Not at hgt
            have hpow : (P.K : ℝ) ^ (P.nativeShell a₁ + 2) ≤ (P.K : ℝ) ^ (P.stateShell za) :=
              pow_le_pow_right₀ (by linarith [P.K_real_ge_two]) (by omega)
            have := mul_le_mul_of_nonneg_left hpow (le_of_lt (P.compAnchor_pos ha1_pos))
            linarith
          by_cases hgt : P.stateShell za < P.nativeShell a₁
          · -- Outward near transfer `za → outNativeState a₁`!
            have harc : P.HasArc za (P.outNativeState a₁) (.nearTransfer e) :=
              ⟨hnear, hpa.symm ▸ hstep, Or.inr ⟨hza, rfl, hgt⟩⟩
            have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
                P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.outNativeState a₁) ∧
                ∀ u ∈ rest.support, P.coord s' ≤ (P.K : ℝ) * P.coord u := by
              intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
              cases rest with
              | nil _ =>
                simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
                nlinarith [P.K_real_ge_two]
              | cons _ _ r' =>
                simp only [Multigraph.Walk.support, List.mem_cons] at hu
                rcases hu with rfl | hu'
                · nlinarith [P.K_real_ge_two]
                · exact hrest_osc.1 u hu'
            obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
              ih hrest_rad hrest_osc (P.outNativeState a₁) rfl rfl (fun _ => rfl) hinv_next
            exact ⟨zb, hpb, hzb, .cons (.nearTransfer e) harc qrest, ⟨rfl, hqmf⟩, by
              simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
          · -- Intrastate outward arc `za → z₁` at shell `stateShell za`!
            have hcases : P.stateShell za = P.nativeShell a₁ ∨ P.stateShell za = P.nativeShell a₁ + 1 := by omega
            obtain ⟨z₁, hz₁_phys, hz₁_out, hz₁_sh⟩ :
                ∃ z₁ : StateVertex P, P.statePhys z₁ = a₁ ∧ P.stateIsOutward z₁ = true ∧
                  P.stateShell z₁ = P.stateShell za := by
              rcases hcases with heq | heq
              · exact ⟨P.outNativeState a₁, rfl, rfl, heq.symm⟩
              · exact ⟨P.outUpperState a₁ ha1_pos, rfl, rfl, by simp [outUpperState, stateShell, heq.symm]⟩
            have harc : P.HasArc za z₁ (.intrastate e) :=
              ⟨hnear, by rw [hpa, hz₁_phys]; exact hstep, Or.inr ⟨hza, hz₁_out, hz₁_sh.symm⟩⟩
            have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
                P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell z₁ ∧
                ∀ u ∈ rest.support, P.coord s' ≤ (P.K : ℝ) * P.coord u := fun _ =>
              ⟨s, hs_pos, hs_anc.trans hanc01, hs_sh.trans hz₁_sh.symm,
                fun u hu => hs_bound u (List.mem_cons_of_mem _ hu)⟩
            obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
              ih hrest_rad hrest_osc z₁ hz₁_phys hz₁_out
                (fun hp => absurd hp ((P.coord_pos_iff a₁).mp ha1_pos)) hinv_next
            exact ⟨zb, hpb, hzb, .cons (.intrastate e) harc qrest, ⟨rfl, hqmf⟩, by
              simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
        · -- Far positive radial edge: MUST be ascending (`K^2 * coord a₀ < coord a₁`)!
          have hnearF : P.isNearRadial e = false := Bool.eq_false_iff.mpr hnear
          have hfar : P.isFarPosRadial e = true := by
            classical
            simp only [isFarPosRadial, decide_eq_true_eq, he_rad, hnearF, true_and, and_true]
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨ha0_pos, ha1_pos⟩; exact ⟨ha1_pos, ha0_pos⟩
          have hfar_gt := ((P.isFarPosRadial_iff e).mp hfar).2.2.2
          have hbound01 := ha0_osc a₁ rest.head_mem_support
          have hasc : (P.K : ℝ) ^ 2 * P.coord a₀ < P.coord a₁ := by
            have hK2 : (P.K : ℝ) < (P.K : ℝ) ^ 2 := by nlinarith [P.K_real_ge_two]
            have hnot_desc : ¬ ((P.K : ℝ) ^ 2 * P.coord a₁ < P.coord a₀) := by nlinarith
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hfar_gt.resolve_left hnot_desc
            · exact hfar_gt.resolve_right hnot_desc
          have harc : P.HasArc za (P.outNativeState a₁) (.farTransfer e) :=
            ⟨hfar, hpa.symm ▸ hstep, Or.inr ⟨hza, rfl, by rw [hpa]; exact hasc⟩⟩
          have hinv_next : 0 < P.coord a₁ → ∃ s', 0 < P.coord s' ∧
              P.compAnchor s' = P.compAnchor a₁ ∧ P.nativeShell s' = P.stateShell (P.outNativeState a₁) ∧
              ∀ u ∈ rest.support, P.coord s' ≤ (P.K : ℝ) * P.coord u := by
            intro _; refine ⟨a₁, ha1_pos, rfl, rfl, fun u hu => ?_⟩
            cases rest with
            | nil _ =>
              simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
              nlinarith [P.K_real_ge_two]
            | cons _ _ r' =>
              simp only [Multigraph.Walk.support, List.mem_cons] at hu
              rcases hu with rfl | hu'
              · nlinarith [P.K_real_ge_two]
              · exact hrest_osc.1 u hu'
          obtain ⟨zb, hpb, hzb, qrest, hqmf, hqlen⟩ :=
            ih hrest_rad hrest_osc (P.outNativeState a₁) rfl rfl (fun _ => rfl) hinv_next
          exact ⟨zb, hpb, hzb, .cons (.farTransfer e) harc qrest, ⟨rfl, hqmf⟩, by
            simp [StateWalk.len, arcLen, Multigraph.Walk.len, hqlen]⟩
  refine hgen w hrad hosc (P.outNativeState x) rfl rfl (fun _ => rfl) (fun hx => ⟨x, hx, rfl, rfl, fun u hu => ?_⟩)
  cases w with
  | nil _ =>
    simp only [Multigraph.Walk.support, List.mem_singleton] at hu; subst hu
    nlinarith [P.K_real_ge_two]
  | cons _ _ rest =>
    simp only [Multigraph.Walk.support, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · nlinarith [P.K_real_ge_two]
    · exact hosc.1 u hu'

/-- Lifting a single radial segment split at an intermediate vertex `m` into an inward prefix
and an outward suffix via a zero-cost phase switch at `m`. -/
theorem lift_radial_run {x m y : Fin G.n}
    (w₁ : G.toMultigraph.Walk x m) (w₂ : G.toMultigraph.Walk m y)
    (hr₁ : P.WalkIsRadial w₁) (hr₂ : P.WalkIsRadial w₂)
    (ho₁ : P.InwardOscBound w₁) (ho₂ : P.OutwardOscBound w₂) :
    ∃ z : StateVertex P, P.statePhys z = y ∧
      ∃ q : P.StateWalk (P.inNativeState x) z, q.isMacroFree ∧ q.len = (w₁.append w₂).len := by
  obtain ⟨zm, hpm, hzm_in, q₁, hmf₁, hlen₁⟩ := P.lift_inward_prefix w₁ hr₁ ho₁
  obtain ⟨zy, hpy, _, q₂, hmf₂, hlen₂⟩ := P.lift_outward_suffix w₂ hr₂ ho₂
  have hsw : P.HasArc zm (P.outNativeState m) .phaseSwitch := ⟨hpm, hzm_in, rfl⟩
  refine ⟨zy, hpy, q₁.append (.cons .phaseSwitch hsw q₂), ?_, ?_⟩
  · rw [StateWalk.isMacroFree_append]; exact ⟨hmf₁, rfl, hmf₂⟩
  · rw [StateWalk.len_append, StateWalk.len, arcLen, zero_add, hlen₁, hlen₂, Multigraph.Walk.len_append]

/-- **Generic Geodesic-Lifting Theorem (`radial_geodesic_lift`)**:
Suppose a physical walk `p : G.Walk s t` has the property that EVERY contiguous radial subwalk
`r` of `p` admits a split `r = r₁ ++ r₂` with `InwardOscBound r₁` and `OutwardOscBound r₂`.
Then `p` lifts to a directed state walk from `inNativeState s` to some valid copy of `t`
of the EXACT same length `p.len`! -/
theorem radial_geodesic_lift {s t : Fin G.n} (p : G.toMultigraph.Walk s t)
    (hsplit : ∀ {a b : Fin G.n} (r : G.toMultigraph.Walk a b),
      P.WalkIsRadial r →
      (∃ (p₁ : G.toMultigraph.Walk s a) (p₂ : G.toMultigraph.Walk b t),
        (p₁.append r).append p₂ = p) →
      ∃ (m : Fin G.n) (r₁ : G.toMultigraph.Walk a m) (r₂ : G.toMultigraph.Walk m b),
        r₁.append r₂ = r ∧ P.WalkIsRadial r₁ ∧ P.WalkIsRadial r₂ ∧
        P.InwardOscBound r₁ ∧ P.OutwardOscBound r₂) :
    ∃ z : StateVertex P, P.statePhys z = t ∧
      ∃ q : P.StateWalk (P.inNativeState s) z, q.len = p.len := by
  -- Decompose any walk `p` by strong induction on `p.edges` at its FIRST macro edge (if any)!
  have hassoc : ∀ {x₁ x₂ x₃ x₄ : Fin G.n} (a : G.toMultigraph.Walk x₁ x₂)
      (b : G.toMultigraph.Walk x₂ x₃) (c : G.toMultigraph.Walk x₃ x₄),
      (a.append b).append c = a.append (b.append c) := by
    intro x₁ x₂ x₃ x₄ a b c
    induction a with
    | nil _ => rfl
    | cons e h r ih => simp [Multigraph.Walk.append, ih]
  -- Helper: split any walk into a radial prefix + (either end or macro edge + suffix):
  have hdecomp : ∀ {a b : Fin G.n} (w : G.toMultigraph.Walk a b),
      (P.WalkIsRadial w) ∨
      (∃ (c d : Fin G.n) (pre : G.toMultigraph.Walk a c) (e : Fin G.m)
        (hstep : G.toMultigraph.EdgeStep c d e) (suf : G.toMultigraph.Walk d b),
        P.WalkIsRadial pre ∧ P.isMacro e = true ∧
        pre.append (.cons e hstep suf) = w ∧ suf.edges < w.edges) := by
    intro a b w
    induction w with
    | nil _ => exact Or.inl trivial
    | cons e hstep rest ih =>
      rename_i x₀ y₀ z₀
      by_cases hm : P.isMacro e = true
      · exact Or.inr ⟨x₀, y₀, .nil x₀, e, hstep, rest, trivial, hm, rfl, by simp [Multigraph.Walk.edges]⟩
      · have hrad_e : P.isMacro e = false := Bool.eq_false_iff.mpr hm
        rcases ih with hrest_rad | ⟨c, d, pre, em, hsm, suf, hpre_rad, hem, heq, hlt⟩
        · exact Or.inl ⟨hrad_e, hrest_rad⟩
        · refine Or.inr ⟨c, d, .cons e hstep pre, em, hsm, suf, ⟨hrad_e, hpre_rad⟩, hem, ?_, ?_⟩
          · simp [Multigraph.Walk.append, heq]
          · simp [Multigraph.Walk.edges]; omega
  -- Prove generalized lifting for any suffix `w` of `p` (`pref.append w = p`) by strong induction on `w.edges`:
  have hlift_suf : ∀ k {a : Fin G.n} (pref : G.toMultigraph.Walk s a) (w : G.toMultigraph.Walk a t),
      pref.append w = p → w.edges ≤ k →
      ∃ z : StateVertex P, P.statePhys z = t ∧
        ∃ q : P.StateWalk (P.inNativeState a) z, q.len = w.len := by
    intro k
    induction k with
    | zero =>
      intro a pref w _ hle
      cases w with
      | nil _ => exact ⟨P.inNativeState t, rfl, .nil _, rfl⟩
      | cons _ _ _ => simp [Multigraph.Walk.edges] at hle
    | succ k ih =>
      intro a pref w hpw hle
      rcases hdecomp w with hrad | ⟨c, d, pre, em, hsm, suf, hpre_rad, hem, hweq, hsuf_lt⟩
      · obtain ⟨m, r₁, r₂, hr_eq, hr₁, hr₂, ho₁, ho₂⟩ :=
          hsplit w hrad ⟨pref, .nil t, by
            have hnil : ∀ {u v : Fin G.n} (q : G.toMultigraph.Walk u v), q.append (.nil v) = q := by
              intro u v q; induction q with | nil _ => rfl | cons _ _ r ihr => simp [Multigraph.Walk.append, ihr]
            rw [hnil, hpw]⟩
        obtain ⟨z, hpt, q, _, hqlen⟩ := P.lift_radial_run r₁ r₂ hr₁ hr₂ ho₁ ho₂
        exact ⟨z, hpt, q, by rw [hqlen, hr_eq]⟩
      · -- Lift radial prefix `pre`, take macro reset `em` to `inNativeState d`, then recurse on `suf`!
        have hsub_pre : (pref.append pre).append (.cons em hsm suf) = p := by
          rw [hassoc, hweq, hpw]
        obtain ⟨m, r₁, r₂, hr_eq, hr₁, hr₂, ho₁, ho₂⟩ :=
          hsplit pre hpre_rad ⟨pref, .cons em hsm suf, hsub_pre⟩
        obtain ⟨zc, hpc, qpre, _, hqpre_len⟩ := P.lift_radial_run r₁ r₂ hr₁ hr₂ ho₁ ho₂
        have hmacro_arc : P.HasArc zc (P.inNativeState d) (.macroReset em) :=
          ⟨hem, hpc.symm ▸ hsm, rfl⟩
        have hpref_d : (pref.append (pre.append (.cons em hsm (.nil d)))).append suf = p := by
          have h1 : ∀ {u v w₁ : Fin G.n} (q : G.toMultigraph.Walk u v) (e : Fin G.m)
              (hs : G.toMultigraph.EdgeStep v w₁ e) (s₂ : G.toMultigraph.Walk w₁ t),
              (q.append (.cons e hs (.nil w₁))).append s₂ = q.append (.cons e hs s₂) := by
            intro u v w₁ q e hs s₂
            induction q with
            | nil _ => rfl
            | cons _ _ r ihr => simp [Multigraph.Walk.append, ihr]
          rw [hassoc, h1 pre em hsm suf, hweq, hpw]
        obtain ⟨zt, hpt, qsuf, hqsuf_len⟩ :=
          ih (pref.append (pre.append (.cons em hsm (.nil d)))) suf hpref_d (by omega)
        refine ⟨zt, hpt, qpre.append (.cons (.macroReset em) hmacro_arc qsuf), ?_⟩
        rw [StateWalk.len_append, StateWalk.len, arcLen, hqpre_len, hr_eq, hqsuf_len,
          ← hweq, Multigraph.Walk.len_append, Multigraph.Walk.len]
  exact hlift_suf p.edges (.nil s) p rfl (le_refl _)

end RadialParams

end SSSP.Local
