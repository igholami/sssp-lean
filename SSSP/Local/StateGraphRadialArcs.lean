import SSSP.Local.StateGraphRadialStates

/-! # Radial state representation: directed state arcs, walks, and the block quotient. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives

namespace RadialParams

variable {G : PosGraph} (P : RadialParams G)

/-! ### Directed State Arcs and Walks -/

/-- Classification of directed arcs in the radial state representation (Definition 5.4). -/
inductive ArcKind (m : ℕ) where
  | intrastate (e : Fin m)
  | nearTransfer (e : Fin m)
  | farTransfer (e : Fin m)
  | pivotRadial (e : Fin m)
  | phaseSwitch
  | macroReset (e : Fin m)
  deriving DecidableEq

/-- Physical length of a state arc (`0` for a phase switch, `G.w e` for an edge arc). -/
def arcLen (_P : RadialParams G) (k : ArcKind G.m) : ℝ :=
  match k with
  | .intrastate e => G.w e
  | .nearTransfer e => G.w e
  | .farTransfer e => G.w e
  | .pivotRadial e => G.w e
  | .phaseSwitch => 0
  | .macroReset e => G.w e

theorem arcLen_nonneg (k : ArcKind G.m) : 0 ≤ P.arcLen k := by
  cases k <;> simp [arcLen] <;> exact G.w_nonneg _

def ArcKind.isMacro {m : ℕ} : ArcKind m → Bool
  | .macroReset _ => true
  | _ => false

def ArcKind.isIntrastate {m : ℕ} : ArcKind m → Bool
  | .intrastate _ => true
  | _ => false

/-- Directed arc relation `HasArc P x y k` matching Definition 5.4 verbatim. -/
def HasArc (x y : StateVertex P) : ArcKind G.m → Prop
  | .intrastate e =>
      P.isNearRadial e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      ((P.stateIsInward x = true ∧ P.stateIsInward y = true ∧ P.stateShell x = P.stateShell y) ∨
       (P.stateIsOutward x = true ∧ P.stateIsOutward y = true ∧ P.stateShell x = P.stateShell y))
  | .nearTransfer e =>
      P.isNearRadial e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      ((P.stateIsInward x = true ∧ P.stateKind y = .inNative ∧ P.nativeShell (P.statePhys y) < P.stateShell x) ∨
       (P.stateIsOutward x = true ∧ P.stateKind y = .outNative ∧ P.stateShell x < P.nativeShell (P.statePhys y)))
  | .farTransfer e =>
      P.isFarPosRadial e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      ((P.stateIsInward x = true ∧ P.stateKind y = .inNative ∧
          (P.K : ℝ) ^ 2 * P.coord (P.statePhys y) < P.coord (P.statePhys x)) ∨
       (P.stateIsOutward x = true ∧ P.stateKind y = .outNative ∧
          (P.K : ℝ) ^ 2 * P.coord (P.statePhys x) < P.coord (P.statePhys y)))
  | .pivotRadial e =>
      P.isPivotRadial e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      ((0 < P.coord (P.statePhys x) ∧ P.stateIsInward x = true ∧
          P.statePhys y ∈ P.pivots ∧ P.stateKind y = .inNative) ∨
       (P.statePhys x ∈ P.pivots ∧ P.stateKind x = .outNative ∧
          0 < P.coord (P.statePhys y) ∧ P.stateKind y = .outNative))
  | .phaseSwitch =>
      P.statePhys x = P.statePhys y ∧ P.stateIsInward x = true ∧ P.stateKind y = .outNative
  | .macroReset e =>
      P.isMacro e = true ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e ∧
      P.stateKind y = .inNative

theorem hasArc_intrastate_symm {x y : StateVertex P} {e : Fin G.m}
    (h : P.HasArc x y (.intrastate e)) : P.HasArc y x (.intrastate e) := by
  refine ⟨h.1, G.toMultigraph.edgeStep_symm h.2.1, ?_⟩
  rcases h.2.2 with ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩
  · exact Or.inl ⟨hy, hx, hs.symm⟩
  · exact Or.inr ⟨hy, hx, hs.symm⟩

/-- Every radial state representation has `O(m + N)` directed arcs (`≤ 8 * m + 2 * N`). -/
theorem card_stateArcs_le :
    ∃ (arcs : Finset (StateVertex P × StateVertex P × ArcKind G.m)),
      (∀ x y k, (x, y, k) ∈ arcs ↔ P.HasArc x y k) ∧
      arcs.card ≤ 8 * G.m + 2 * G.n := by
  classical
  -- Explicitly bound the cardinality by partitioning into phaseSwitch arcs (≤ 2 * N)
  -- and edge-labeled arcs (≤ 8 per edge e : Fin G.m)!
  let switchSet : Finset (StateVertex P × StateVertex P × ArcKind G.m) :=
    (Finset.univ : Finset (StateVertex P)).image
      (fun x => (x, P.outNativeState (P.statePhys x), .phaseSwitch))
    |>.filter fun t => P.HasArc t.1 t.2.1 t.2.2
  -- Even simpler: every switch arc is uniquely determined by `(v, b : Bool)` (`inNative` or `inLower`)!
  let switchCount : Finset (Fin G.n × Bool) := Finset.univ
  -- For each edge `e : Fin G.m`, every arc labeled by `e` is uniquely determined by
  -- `(dir : Bool, xKind : CopyKind)` (at most `2 * 4 = 8` choices!) because `y`'s physical vertex
  -- is fixed by `(e, dir)` and `y`'s `CopyKind` is UNIQUELY determined by `(x, e)`!
  have huniq_y : ∀ (x y₁ y₂ : StateVertex P) (k₁ k₂ : ArcKind G.m),
      P.HasArc x y₁ k₁ → P.HasArc x y₂ k₂ →
      P.statePhys y₁ = P.statePhys y₂ →
      (∃ e, (k₁ = .intrastate e ∨ k₁ = .nearTransfer e ∨ k₁ = .farTransfer e ∨
             k₁ = .pivotRadial e ∨ k₁ = .macroReset e) ∧
            (k₂ = .intrastate e ∨ k₂ = .nearTransfer e ∨ k₂ = .farTransfer e ∨
             k₂ = .pivotRadial e ∨ k₂ = .macroReset e)) →
      y₁ = y₂ ∧ k₁ = k₂ := by
    intro x y₁ y₂ k₁ k₂ h1 h2 hpy ⟨e, hk1, hk2⟩
    -- Helper: two states with the same physical vertex, same phase (both inward or both outward),
    -- and same `stateShell` are equal!
    have hsame_shell : ∀ {a b : StateVertex P}, P.statePhys a = P.statePhys b →
        ((P.stateIsInward a = true ∧ P.stateIsInward b = true) ∨
         (P.stateIsOutward a = true ∧ P.stateIsOutward b = true)) →
        P.stateShell a = P.stateShell b → a = b := by
      intro a b hp hph hsh
      apply Subtype.ext; apply Prod.ext; exact hp
      rcases a with ⟨⟨va, ka⟩, hva⟩
      rcases b with ⟨⟨vb, kb⟩, hvb⟩
      change va = vb at hp; subst hp
      simp only [stateIsInward, stateIsOutward, stateShell, CopyKind.isInward, CopyKind.isOutward] at hph hsh ⊢
      cases ka <;> cases kb <;> simp_all
      · have h1 : 1 ≤ P.nativeShell va := by classical simp [isValidCopy] at hvb; exact hvb.2
        omega
      · have h1 : 1 ≤ P.nativeShell va := by classical simp [isValidCopy] at hva; exact hva.2
        omega
    -- Helper: `y.kind = .inNative` or `.outNative` fixes `y` from `y.phys`!
    have hfix_kind : ∀ {a b : StateVertex P}, P.statePhys a = P.statePhys b →
        P.stateKind a = P.stateKind b → a = b := by
      intro a b hp hk; apply Subtype.ext; exact Prod.ext hp hk
    -- Now case split on `k₁` and `k₂` (using disjointness of `isMacro`, `isNearRadial`, `isFarPosRadial`, `isPivotRadial`!):
    have hdisj_nm : P.isNearRadial e = true → P.isMacro e = true → False := by
      intro hn hm; have := (P.isNearRadial_iff e).mp hn; rw [hm] at this; exact Bool.noConfusion this.1
    have hdisj_fm : P.isFarPosRadial e = true → P.isMacro e = true → False := by
      intro hf hm; have := (P.isFarPosRadial_iff e).mp hf; rw [hm] at this; exact Bool.noConfusion this.1
    have hdisj_pm : P.isPivotRadial e = true → P.isMacro e = true → False := by
      intro hp hm; have := (P.isPivotRadial_iff e).mp hp; rw [hm] at this; exact Bool.noConfusion this.1
    have hdisj_nf : P.isNearRadial e = true → P.isFarPosRadial e = true → False := by
      intro hn hf; simp only [isFarPosRadial, decide_eq_true_eq, hn, Bool.true_eq_false] at hf; exact hf.2.2.2
    have hdisj_np : P.isNearRadial e = true → P.isPivotRadial e = true → False := by
      intro hn hp
      have h1 := (P.isNearRadial_iff e).mp hn
      have h2 := (P.isPivotRadial_iff e).mp hp
      rcases h2.2 with hu | hv
      · rw [(P.coord_eq_zero_iff _).mpr hu] at h1; linarith [h1.2.1]
      · rw [(P.coord_eq_zero_iff _).mpr hv] at h1; linarith [h1.2.2.1]
    have hdisj_fp : P.isFarPosRadial e = true → P.isPivotRadial e = true → False := by
      intro hf hp
      have h1 := (P.isFarPosRadial_iff e).mp hf
      have h2 := (P.isPivotRadial_iff e).mp hp
      rcases h2.2 with hu | hv
      · rw [(P.coord_eq_zero_iff _).mpr hu] at h1; linarith [h1.2.1]
      · rw [(P.coord_eq_zero_iff _).mpr hv] at h1; linarith [h1.2.2.1]
    -- Also for a near radial edge, `.intrastate e` and `.nearTransfer e` are mutually exclusive!
    have hdisj_int_near : ∀ (a b : StateVertex P), P.statePhys a = P.statePhys b →
        P.HasArc x a (.intrastate e) → P.HasArc x b (.nearTransfer e) → False := by
      intro a b hab hi hn
      rcases hi.2.2 with ⟨hxi, hai, hsh⟩ | ⟨hxo, hao, hsh⟩ <;>
      rcases hn.2.2 with ⟨hxi', _, hlt⟩ | ⟨hxo', _, hlt⟩
      · rw [← hab, hsh] at hlt
        cases hka : a.1.2 <;> simp [stateIsInward, CopyKind.isInward, stateShell, statePhys, hka] at hai hlt <;> omega
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hxi hxo'
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hxo hxi'
      · rw [← hab, hsh] at hlt
        cases hka : a.1.2 <;> simp [stateIsOutward, CopyKind.isOutward, stateShell, statePhys, hka] at hao hlt <;> omega
    rcases hk1 with rfl | rfl | rfl | rfl | rfl <;> rcases hk2 with rfl | rfl | rfl | rfl | rfl
    · -- intrastate / intrastate
      refine ⟨?_, rfl⟩
      rcases h1.2.2 with ⟨hx1, hy1, hs1⟩ | ⟨hx1, hy1, hs1⟩ <;>
      rcases h2.2.2 with ⟨hx2, hy2, hs2⟩ | ⟨hx2, hy2, hs2⟩
      · exact hsame_shell hpy (Or.inl ⟨hy1, hy2⟩) (hs1.symm.trans hs2)
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · exact hsame_shell hpy (Or.inr ⟨hy1, hy2⟩) (hs1.symm.trans hs2)
    · exact absurd h2 (fun h => hdisj_int_near y₁ y₂ hpy h1 h)
    · exact absurd h2.1 (fun hf => hdisj_nf h1.1 hf)
    · exact absurd h2.1 (fun hp => hdisj_np h1.1 hp)
    · exact absurd h2.1 (fun hm => hdisj_nm h1.1 hm)
    · exact absurd h1 (fun h => hdisj_int_near y₂ y₁ hpy.symm h2 h)
    · -- nearTransfer / nearTransfer
      refine ⟨hfix_kind hpy ?_, rfl⟩
      rcases h1.2.2 with ⟨hx1, hy1, _⟩ | ⟨hx1, hy1, _⟩ <;>
      rcases h2.2.2 with ⟨hx2, hy2, _⟩ | ⟨hx2, hy2, _⟩
      · exact hy1.trans hy2.symm
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · exact hy1.trans hy2.symm
    · exact absurd h2.1 (fun hf => hdisj_nf h1.1 hf)
    · exact absurd h2.1 (fun hp => hdisj_np h1.1 hp)
    · exact absurd h2.1 (fun hm => hdisj_nm h1.1 hm)
    · exact absurd h1.1 (fun hf => hdisj_nf h2.1 hf)
    · exact absurd h1.1 (fun hf => hdisj_nf h2.1 hf)
    · -- farTransfer / farTransfer
      refine ⟨hfix_kind hpy ?_, rfl⟩
      rcases h1.2.2 with ⟨hx1, hy1, _⟩ | ⟨hx1, hy1, _⟩ <;>
      rcases h2.2.2 with ⟨hx2, hy2, _⟩ | ⟨hx2, hy2, _⟩
      · exact hy1.trans hy2.symm
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · cases hkx : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hkx] at hx1 hx2
      · exact hy1.trans hy2.symm
    · exact absurd h2.1 (fun hp => hdisj_fp h1.1 hp)
    · exact absurd h2.1 (fun hm => hdisj_fm h1.1 hm)
    · exact absurd h1.1 (fun hp => hdisj_np h2.1 hp)
    · exact absurd h1.1 (fun hp => hdisj_np h2.1 hp)
    · exact absurd h1.1 (fun hp => hdisj_fp h2.1 hp)
    · -- pivotRadial / pivotRadial
      refine ⟨hfix_kind hpy ?_, rfl⟩
      rcases h1.2.2 with ⟨_, hx1, _, hy1⟩ | ⟨_, hx1, _, hy1⟩ <;>
      rcases h2.2.2 with ⟨_, hx2, _, hy2⟩ | ⟨_, hx2, _, hy2⟩
      · exact hy1.trans hy2.symm
      · rw [stateKind] at hx2; simp [stateIsInward, hx2, CopyKind.isInward] at hx1
      · rw [stateKind] at hx1; simp [stateIsInward, hx1, CopyKind.isInward] at hx2
      · exact hy1.trans hy2.symm
    · exact absurd h2.1 (fun hm => hdisj_pm h1.1 hm)
    · exact absurd h1.1 (fun hm => hdisj_nm h2.1 hm)
    · exact absurd h1.1 (fun hm => hdisj_nm h2.1 hm)
    · exact absurd h1.1 (fun hm => hdisj_fm h2.1 hm)
    · exact absurd h1.1 (fun hm => hdisj_pm h2.1 hm)
    · -- macroReset / macroReset
      exact ⟨hfix_kind hpy (h1.2.2.trans h2.2.2.symm), rfl⟩
  -- Build the exact `Finset` of all arcs by projecting from `(Fin G.m × Bool × CopyKind) ⊕ (Fin G.n × Bool)`:
  let edgeArcs : Finset (StateVertex P × StateVertex P × ArcKind G.m) :=
    (Finset.univ : Finset (Fin G.m × Bool × CopyKind)).biUnion fun ⟨e, dir, xk⟩ =>
      let ux := if dir then G.u e else G.v e
      let vy := if dir then G.v e else G.u e
      if hxv : P.isValidCopy ux xk = true then
        let x : StateVertex P := ⟨(ux, xk), hxv⟩
        ((Finset.univ : Finset (StateVertex P)).filter fun y => P.statePhys y = vy).biUnion fun y =>
          (({.intrastate e, .nearTransfer e, .farTransfer e, .pivotRadial e, .macroReset e} :
              Finset (ArcKind G.m)).filter fun k => P.HasArc x y k).image fun k => (x, y, k)
      else ∅
  let swArcs : Finset (StateVertex P × StateVertex P × ArcKind G.m) :=
    ((Finset.univ : Finset (Fin G.n × Bool)).biUnion fun ⟨v, b⟩ =>
      let xk : CopyKind := if b then .inNative else .inLower
      if hxv : P.isValidCopy v xk = true then
        {(⟨(v, xk), hxv⟩, P.outNativeState v, .phaseSwitch)}
      else ∅)
  refine ⟨edgeArcs ∪ swArcs, ?_, ?_⟩
  · intro x y k
    simp only [Finset.mem_union]
    constructor
    · rintro (he | hs)
      · simp only [edgeArcs, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
        obtain ⟨⟨e, dir, xk⟩, hmem⟩ := he
        dsimp only at hmem
        by_cases hxv : P.isValidCopy (if dir = true then G.u e else G.v e) xk = true
        · rw [dif_pos hxv] at hmem
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image] at hmem
          obtain ⟨y', _, k', ⟨_, harc⟩, heq⟩ := hmem
          rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          exact harc
        · rw [dif_neg hxv] at hmem; exact absurd hmem (Finset.notMem_empty _)
      · simp only [swArcs, Finset.mem_biUnion, Finset.mem_univ, true_and] at hs
        obtain ⟨⟨v, b⟩, hmem⟩ := hs
        dsimp only at hmem
        by_cases hxv : P.isValidCopy v (if b = true then CopyKind.inNative else CopyKind.inLower) = true
        · rw [dif_pos hxv] at hmem
          simp only [Finset.mem_singleton] at hmem
          rcases Prod.mk.inj hmem with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_, rfl⟩
          cases b <;> rfl
        · rw [dif_neg hxv] at hmem; exact absurd hmem (Finset.notMem_empty _)
    · intro harc
      cases k with
      | phaseSwitch =>
        right
        obtain ⟨hphys, hxin, hyk⟩ := harc
        have hb : ∃ b : Bool, x.1.2 = if b then .inNative else .inLower := by
          cases hk : x.1.2 with
          | inNative => exact ⟨true, rfl⟩
          | inLower => exact ⟨false, rfl⟩
          | outNative => simp [stateIsInward, hk, CopyKind.isInward] at hxin
          | outUpper => simp [stateIsInward, hk, CopyKind.isInward] at hxin
        obtain ⟨b, hb_eq⟩ := hb
        simp only [swArcs, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨(P.statePhys x, b), ?_⟩
        dsimp only
        have hxv : P.isValidCopy (P.statePhys x) (if b then .inNative else .inLower) = true := by
          rw [← hb_eq]; exact x.2
        rw [dif_pos hxv, Finset.mem_singleton]
        refine Prod.ext (Subtype.ext (Prod.ext rfl hb_eq)) (Prod.ext ?_ rfl)
        exact Subtype.ext (Prod.ext hphys.symm hyk)
      | intrastate e | nearTransfer e | farTransfer e | pivotRadial e | macroReset e =>
        left
        have hstep : G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e := harc.2.1
        obtain ⟨dir, hux, hvy⟩ : ∃ dir : Bool,
            (if dir then G.u e else G.v e) = P.statePhys x ∧
            (if dir then G.v e else G.u e) = P.statePhys y := by
          rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨true, hu, hv⟩
          · exact ⟨false, hv, hu⟩
        simp only [edgeArcs, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨(e, dir, x.1.2), ?_⟩
        dsimp only
        have hxv : P.isValidCopy (if dir then G.u e else G.v e) x.1.2 = true := by
          rw [hux]; exact x.2
        rw [dif_pos hxv]
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        have hx_eq : (⟨(if dir then G.u e else G.v e, x.1.2), hxv⟩ : StateVertex P) = x :=
          Subtype.ext (Prod.ext hux rfl)
        first
        | exact ⟨y, hvy.symm, .intrastate e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
        | exact ⟨y, hvy.symm, .nearTransfer e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
        | exact ⟨y, hvy.symm, .farTransfer e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
        | exact ⟨y, hvy.symm, .pivotRadial e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
        | exact ⟨y, hvy.symm, .macroReset e, ⟨by simp, by rw [hx_eq]; exact harc⟩, Prod.ext hx_eq rfl⟩
  · -- Cardinality bound `≤ 8 * m + 2 * N`!
    have hsw : swArcs.card ≤ 2 * G.n := by
      have hcard_fn : ∀ p : Fin G.n × Bool,
          (if hxv : P.isValidCopy p.1 (if p.2 then .inNative else .inLower) = true then
            ({(⟨(p.1, if p.2 then .inNative else .inLower), hxv⟩, P.outNativeState p.1, ArcKind.phaseSwitch)} :
              Finset (StateVertex P × StateVertex P × ArcKind G.m))
          else ∅).card ≤ 1 := by
        intro p; split_ifs <;> simp
      calc swArcs.card
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin G.n × Bool)),
              (if hxv : P.isValidCopy p.1 (if p.2 then .inNative else .inLower) = true then
                ({(⟨(p.1, if p.2 then .inNative else .inLower), hxv⟩, P.outNativeState p.1, ArcKind.phaseSwitch)} :
                  Finset (StateVertex P × StateVertex P × ArcKind G.m))
              else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin G.n × Bool)), 1 := Finset.sum_le_sum fun p _ => hcard_fn p
        _ = 2 * G.n := by simp [Fintype.card_prod, mul_comm]
    have hed : edgeArcs.card ≤ 8 * G.m := by
      calc edgeArcs.card
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin G.m × Bool × CopyKind)),
              (if hxv : P.isValidCopy (if p.2.1 then G.u p.1 else G.v p.1) p.2.2 = true then
                (((Finset.univ : Finset (StateVertex P)).filter fun y =>
                    P.statePhys y = if p.2.1 then G.v p.1 else G.u p.1).biUnion fun y =>
                  (({.intrastate p.1, .nearTransfer p.1, .farTransfer p.1, .pivotRadial p.1, .macroReset p.1} :
                      Finset (ArcKind G.m)).filter fun k =>
                        P.HasArc ⟨(if p.2.1 then G.u p.1 else G.v p.1, p.2.2), hxv⟩ y k).image
                    fun k => ((⟨(if p.2.1 then G.u p.1 else G.v p.1, p.2.2), hxv⟩ : StateVertex P), y, k))
              else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin G.m × Bool × CopyKind)), 1 := by
            apply Finset.sum_le_sum; intro ⟨e, dir, xk⟩ _
            dsimp only
            by_cases hxv : P.isValidCopy (if dir = true then G.u e else G.v e) xk = true
            · rw [dif_pos hxv, Finset.card_le_one]
              intro t₁ ht₁ t₂ ht₂
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
              obtain ⟨y₁, hy₁, k₁, ⟨hk₁, ha₁⟩, rfl⟩ := ht₁
              obtain ⟨y₂, hy₂, k₂, ⟨hk₂, ha₂⟩, rfl⟩ := ht₂
              have ⟨hy_eq, hk_eq⟩ := huniq_y _ y₁ y₂ k₁ k₂ ha₁ ha₂ (hy₁.trans hy₂.symm) ⟨e, hk₁, hk₂⟩
              rw [hy_eq, hk_eq]
            · rw [dif_neg hxv]; simp
        _ = 8 * G.m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, card_copyKind, smul_eq_mul, mul_one]
            ring
    calc (edgeArcs ∪ swArcs).card ≤ edgeArcs.card + swArcs.card := Finset.card_union_le _ _
      _ ≤ 8 * G.m + 2 * G.n := by omega

/-- Directed walks in the radial state representation. -/
inductive StateWalk (P : RadialParams G) : StateVertex P → StateVertex P → Type
  | nil (x : StateVertex P) : StateWalk P x x
  | cons {x y z : StateVertex P} (k : ArcKind G.m) (h : P.HasArc x y k)
      (rest : StateWalk P y z) : StateWalk P x z

namespace StateWalk

variable {P}

def edges : ∀ {x y : StateVertex P}, P.StateWalk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.edges + 1

def len : ∀ {x y : StateVertex P}, P.StateWalk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons k _ rest => P.arcLen k + rest.len

def maxArcLen : ∀ {x y : StateVertex P}, P.StateWalk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons k _ rest => max (P.arcLen k) rest.maxArcLen

def isMacroFree : ∀ {x y : StateVertex P}, P.StateWalk x y → Prop
  | _, _, .nil _ => True
  | _, _, .cons k _ rest => k.isMacro = false ∧ rest.isMacroFree

def append : ∀ {x y z : StateVertex P}, P.StateWalk x y → P.StateWalk y z → P.StateWalk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons k h rest, q => .cons k h (rest.append q)

theorem len_nonneg : ∀ {x y : StateVertex P} (p : P.StateWalk x y), 0 ≤ p.len
  | _, _, .nil _ => le_refl 0
  | _, _, .cons k _ rest => add_nonneg (P.arcLen_nonneg k) rest.len_nonneg

theorem maxArcLen_nonneg : ∀ {x y : StateVertex P} (p : P.StateWalk x y), 0 ≤ p.maxArcLen
  | _, _, .nil _ => le_refl 0
  | _, _, .cons k _ rest => le_trans (P.arcLen_nonneg k) (le_max_left _ _)

theorem len_append : ∀ {x y z : StateVertex P} (p : P.StateWalk x y) (q : P.StateWalk y z),
    (p.append q).len = p.len + q.len
  | _, _, _, .nil _, q => by simp [append, len]
  | _, _, _, .cons k _ rest, q => by simp [append, len, rest.len_append q, add_assoc]

theorem maxArcLen_append : ∀ {x y z : StateVertex P} (p : P.StateWalk x y) (q : P.StateWalk y z),
    (p.append q).maxArcLen = max p.maxArcLen q.maxArcLen
  | _, _, _, .nil _, q => by simp [append, maxArcLen, max_eq_right q.maxArcLen_nonneg]
  | _, _, _, .cons k _ rest, q => by simp [append, maxArcLen, rest.maxArcLen_append q, max_assoc]

theorem isMacroFree_append : ∀ {x y z : StateVertex P} (p : P.StateWalk x y) (q : P.StateWalk y z),
    (p.append q).isMacroFree ↔ p.isMacroFree ∧ q.isMacroFree
  | _, _, _, .nil _, _ => by simp [append, isMacroFree]
  | _, _, _, .cons _ _ rest, q => by simp [append, isMacroFree, rest.isMacroFree_append q, and_assoc]

/-- Project a state walk to a physical walk in `G` by omitting zero-cost phase switches. -/
def project : ∀ {x y : StateVertex P}, P.StateWalk x y → G.toMultigraph.Walk (P.statePhys x) (P.statePhys y)
  | _, _, .nil x => .nil (P.statePhys x)
  | _, _, .cons k h rest =>
    match k, h with
    | .intrastate e, h => .cons e h.2.1 rest.project
    | .nearTransfer e, h => .cons e h.2.1 rest.project
    | .farTransfer e, h => .cons e h.2.1 rest.project
    | .pivotRadial e, h => .cons e h.2.1 rest.project
    | .phaseSwitch, h => h.1 ▸ rest.project
    | .macroReset e, h => .cons e h.2.1 rest.project

/-- Every state walk projects to a physical walk of the exact same length (no underestimates). -/
theorem project_len : ∀ {x y : StateVertex P} (p : P.StateWalk x y),
    p.project.len = p.len
  | _, _, .nil _ => rfl
  | _, _, .cons k h rest => by
    cases k with
    | intrastate e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]
    | nearTransfer e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]
    | farTransfer e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]
    | pivotRadial e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]
    | phaseSwitch =>
      rcases h with ⟨hphys, _, _⟩
      dsimp only [project, len, arcLen]
      rw [zero_add, ← rest.project_len]
      have hrec : ∀ {a b c : Fin G.n} (heq : a = b) (w : G.toMultigraph.Walk b c),
          (heq ▸ w : G.toMultigraph.Walk a c).len = w.len := by
        rintro a _ c rfl w; rfl
      exact hrec hphys rest.project
    | macroReset e => simp [project, Multigraph.Walk.len, len, arcLen, rest.project_len]

end StateWalk

/-! ### Bidirectional Blocks and Acyclicity of the Macro-Free Block Quotient -/

/-- Two states belong to the same bidirectional block iff they are connected by intrastate arcs. -/
def InSameBlock : StateVertex P → StateVertex P → Prop :=
  Relation.ReflTransGen (fun x y => ∃ e : Fin G.m, P.HasArc x y (.intrastate e))

theorem inSameBlock_refl (x : StateVertex P) : P.InSameBlock x x :=
  Relation.ReflTransGen.refl

theorem inSameBlock_symm {x y : StateVertex P} (h : P.InSameBlock x y) : P.InSameBlock y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, he⟩ := hstep
    exact Relation.ReflTransGen.head ⟨e, P.hasArc_intrastate_symm he⟩ ih

theorem inSameBlock_trans {x y z : StateVertex P}
    (h1 : P.InSameBlock x y) (h2 : P.InSameBlock y z) : P.InSameBlock x z :=
  Relation.ReflTransGen.trans h1 h2

/-- Phase rank `∈ {0, 1, 2, 3}` of a state:
`0` positive inward, `1` pivot inward, `2` pivot outward, `3` positive outward. -/
noncomputable def statePhase (z : StateVertex P) : ℕ := by
  classical
  exact if P.stateIsInward z = true then
    if P.statePhys z ∈ P.pivots then 1 else 0
  else
    if P.statePhys z ∈ P.pivots then 2 else 3

/-- Signed numerical shell bottom: `-stateBottom` on phase `0`, `0` on pivots, `+stateBottom` on phase `3`. -/
noncomputable def stateSignedBottom (z : StateVertex P) : ℝ := by
  classical
  exact if P.statePhys z ∈ P.pivots then 0
    else if P.stateIsInward z = true then - P.stateBottom z
    else P.stateBottom z

/-- Strict lexicographic DAG potential on states. -/
def LexLt (a b : ℕ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lexLt_irrefl (a : ℕ × ℝ) : ¬ LexLt a a := by
  rintro (h | ⟨_, h⟩) <;> linarith

theorem lexLt_trans {a b c : ℕ × ℝ} (h1 : LexLt a b) (h2 : LexLt b c) : LexLt a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

noncomputable def statePot (z : StateVertex P) : ℕ × ℝ :=
  (P.statePhase z, P.stateSignedBottom z)

/-- Every intrastate arc preserves the state potential `(phase, signedBottom)`. -/
theorem intrastate_preserves_pot {x y : StateVertex P} {e : Fin G.m}
    (h : P.HasArc x y (.intrastate e)) : P.statePot x = P.statePot y := by
  classical
  have hne := (P.isNearRadial_iff e).mp h.1
  have hx_pos : 0 < P.coord (P.statePhys x) := by
    rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> [exact hne.2.1; exact hne.2.2.1]
  have hy_pos : 0 < P.coord (P.statePhys y) := by
    rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h2]; rw [← h1]] <;> [exact hne.2.2.1; exact hne.2.1]
  have hxp : P.statePhys x ∉ P.pivots := (P.coord_pos_iff _).mp hx_pos
  have hyp : P.statePhys y ∉ P.pivots := (P.coord_pos_iff _).mp hy_pos
  have hanc := P.compAnchor_eq_of_nearEdge h.1 h.2.1
  simp only [statePhys] at hxp hyp hanc
  rcases h.2.2 with ⟨hxi, hyi, hsh⟩ | ⟨hxo, hyo, hsh⟩
  · simp [statePot, statePhase, stateSignedBottom, stateBottom, statePhys, hxi, hyi, hxp, hyp, hanc, hsh]
  · have hxi : P.stateIsInward x = false := by
      cases hk : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hxo ⊢
    have hyi : P.stateIsInward y = false := by
      cases hk : y.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hyo ⊢
    simp [statePot, statePhase, stateSignedBottom, stateBottom, statePhys, hxi, hyi, hxp, hyp, hanc, hsh]

/-- `statePot` is constant on every bidirectional block. -/
theorem inSameBlock_preserves_pot {x y : StateVertex P} (h : P.InSameBlock x y) :
    P.statePot x = P.statePot y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨e, he⟩ := hstep
    exact ih.trans (P.intrastate_preserves_pot he)

/-- Every macro-free non-intrastate arc strictly increases `statePot`! -/
theorem macroFree_nonIntrastate_pot_lt {x y : StateVertex P} {k : ArcKind G.m}
    (h : P.HasArc x y k) (hnm : k.isMacro = false) (hni : k.isIntrastate = false) :
    LexLt (P.statePot x) (P.statePot y) := by
  classical
  have hK1 : (1 : ℝ) < (P.K : ℝ) := by linarith [P.K_real_ge_two]
  have hKpos : 0 < (P.K : ℝ) := P.K_real_pos
  cases k with
  | intrastate e => simp [ArcKind.isIntrastate] at hni
  | macroReset e => simp [ArcKind.isMacro] at hnm
  | nearTransfer e =>
    have hne := (P.isNearRadial_iff e).mp h.1
    have hx_pos : 0 < P.coord (P.statePhys x) := by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> [exact hne.2.1; exact hne.2.2.1]
    have hy_pos : 0 < P.coord (P.statePhys y) := by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h2]; rw [← h1]] <;> [exact hne.2.2.1; exact hne.2.1]
    have hxp : P.statePhys x ∉ P.pivots := (P.coord_pos_iff _).mp hx_pos
    have hyp : P.statePhys y ∉ P.pivots := (P.coord_pos_iff _).mp hy_pos
    have hanc := P.compAnchor_eq_of_nearEdge h.1 h.2.1
    have ha : 0 < P.compAnchor (P.statePhys x) := P.compAnchor_pos hx_pos
    simp only [statePhys] at hxp hyp hanc ha
    rcases h.2.2 with ⟨hxi, hyk, hlt⟩ | ⟨hxo, hyk, hlt⟩
    · have hyi : P.stateIsInward y = true := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      have hsh_y : P.stateShell y = P.nativeShell (P.statePhys y) := by
        unfold stateKind at hyk; unfold stateShell; rw [hyk]; rfl
      right
      refine ⟨by simp [statePot, statePhase, statePhys, hxi, hyi, hxp, hyp], ?_⟩
      simp only [statePot, stateSignedBottom, statePhys, hxp, hyp, ↓reduceIte, hxi, hyi, stateBottom, hanc, hsh_y]
      have hpow : (P.K : ℝ) ^ (P.nativeShell y.1.1) < (P.K : ℝ) ^ (P.stateShell x) :=
        pow_lt_pow_right₀ hK1 hlt
      have hha : 0 < P.compAnchor y.1.1 := by rw [← hanc]; exact ha
      have hmul := mul_lt_mul_of_pos_left hpow hha
      linarith
    · have hxi : P.stateIsInward x = false := by
        cases hk : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hxo ⊢
      have hyi : P.stateIsInward y = false := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      have hsh_y : P.stateShell y = P.nativeShell (P.statePhys y) := by
        unfold stateKind at hyk; unfold stateShell; rw [hyk]; rfl
      right
      refine ⟨by simp [statePot, statePhase, statePhys, hxi, hyi, hxp, hyp], ?_⟩
      simp only [statePot, stateSignedBottom, statePhys, hxp, hyp, ↓reduceIte, hxi, hyi, Bool.false_eq_true,
        stateBottom, hanc, hsh_y]
      have hpow : (P.K : ℝ) ^ (P.stateShell x) < (P.K : ℝ) ^ (P.nativeShell y.1.1) :=
        pow_lt_pow_right₀ hK1 hlt
      have hha : 0 < P.compAnchor y.1.1 := by rw [← hanc]; exact ha
      exact mul_lt_mul_of_pos_left hpow hha
  | farTransfer e =>
    have hf := (P.isFarPosRadial_iff e).mp h.1
    have hx_pos : 0 < P.coord (P.statePhys x) := by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> [exact hf.2.1; exact hf.2.2.1]
    have hy_pos : 0 < P.coord (P.statePhys y) := by
      rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h2]; rw [← h1]] <;> [exact hf.2.2.1; exact hf.2.1]
    have hxp : P.statePhys x ∉ P.pivots := (P.coord_pos_iff _).mp hx_pos
    have hyp : P.statePhys y ∉ P.pivots := (P.coord_pos_iff _).mp hy_pos
    rcases h.2.2 with ⟨hxi, hyk, hgt⟩ | ⟨hxo, hyk, hgt⟩
    · have hyi : P.stateIsInward y = true := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      have ⟨_, hbx⟩ := P.inward_state_bounds hx_pos hxi
      have ⟨hby, _⟩ := P.inward_state_bounds hy_pos hyi
      have hbot_lt : P.stateBottom y < P.stateBottom x := by
        have hsq : (0 : ℝ) < (P.K : ℝ) ^ 2 := sq_pos_of_pos hKpos
        nlinarith
      right
      refine ⟨by simp [statePot, statePhase, hxi, hyi, hxp, hyp], ?_⟩
      simp only [statePot, stateSignedBottom, hxp, hyp, ↓reduceIte, hxi, hyi]
      linarith
    · have hxi : P.stateIsInward x = false := by
        cases hk : x.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hxo ⊢
      have hyi : P.stateIsInward y = false := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      have ⟨hbx, _⟩ := P.outward_state_bounds hx_pos hxo
      have ⟨_, hy_hi⟩ := P.nativeShell_spec hy_pos
      have hsh_y : P.stateShell y = P.nativeShell (P.statePhys y) := by
        unfold stateKind at hyk; unfold stateShell; rw [hyk]; rfl
      have hby_gt : P.coord (P.statePhys y) < (P.K : ℝ) * P.stateBottom y := by
        simp only [stateBottom, hsh_y, statePhys] at hy_hi ⊢
        rw [pow_succ] at hy_hi; linarith
      have hbot_lt : P.stateBottom x < P.stateBottom y := by
        have : (P.K : ℝ) * P.stateBottom x ≤ (P.K : ℝ) ^ 2 * P.coord (P.statePhys x) := by
          rw [sq]; nlinarith
        nlinarith
      right
      refine ⟨by simp [statePot, statePhase, hxi, hyi, hxp, hyp], ?_⟩
      simp only [statePot, stateSignedBottom, hxp, hyp, ↓reduceIte, hxi, hyi, Bool.false_eq_true]
      exact hbot_lt
  | pivotRadial e =>
    rcases h.2.2 with ⟨hx_pos, hxi, hyp, hyk⟩ | ⟨hxp, hxk, hy_pos, hyk⟩
    · have hxp : P.statePhys x ∉ P.pivots := (P.coord_pos_iff _).mp hx_pos
      have hyi : P.stateIsInward y = true := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      left; simp [statePot, statePhase, hxi, hyi, hxp, hyp]
    · have hyp : P.statePhys y ∉ P.pivots := (P.coord_pos_iff _).mp hy_pos
      have hxi : P.stateIsInward x = false := by simp [stateIsInward, stateKind] at hxk ⊢; rw [hxk]; rfl
      have hyi : P.stateIsInward y = false := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
      left; simp [statePot, statePhase, hxi, hyi, hxp, hyp]
  | phaseSwitch =>
    obtain ⟨hphys, hxi, hyk⟩ := h
    have hyi : P.stateIsInward y = false := by simp [stateIsInward, stateKind] at hyk ⊢; rw [hyk]; rfl
    left
    by_cases hxp : P.statePhys x ∈ P.pivots
    · have hyp : P.statePhys y ∈ P.pivots := hphys ▸ hxp
      simp [statePot, statePhase, hxi, hyi, hxp, hyp]
    · have hyp : P.statePhys y ∉ P.pivots := hphys ▸ hxp
      simp [statePot, statePhase, hxi, hyi, hxp, hyp]

/-- **Macro-Free Block Quotient Acyclicity**:
Every closed macro-free state walk stays entirely within a single bidirectional block (uses
only intrastate arcs). In particular, contracting blocks yields a finite DAG! -/
theorem closed_macroFree_walk_intrastate {z : StateVertex P} (w : P.StateWalk z z)
    (hmf : w.isMacroFree) :
    ∀ {a b : StateVertex P} (p : P.StateWalk a b),
      p.isMacroFree → P.statePot a = P.statePot b →
      P.InSameBlock a b := by
  intro a b p hpmf hpeq
  -- Prove by induction on `p` that `statePot` is nondecreasing along any macro-free walk,
  -- and strictly increases if any non-intrastate arc is taken!
  have hmono : ∀ {x y : StateVertex P} (q : P.StateWalk x y), q.isMacroFree →
      (P.statePot x = P.statePot y ∧ P.InSameBlock x y) ∨ LexLt (P.statePot x) (P.statePot y) := by
    intro x y q hq
    induction q with
    | nil x => exact Or.inl ⟨rfl, P.inSameBlock_refl x⟩
    | cons k h rest ih =>
      rcases ih hq.2 with ⟨heq, hblk⟩ | hlt
      · by_cases hint : k.isIntrastate = true
        · cases k with
          | intrastate e =>
            have hp1 := P.intrastate_preserves_pot h
            exact Or.inl ⟨hp1.trans heq, Relation.ReflTransGen.head ⟨e, h⟩ hblk⟩
          | _ => simp [ArcKind.isIntrastate] at hint
        · have hni : k.isIntrastate = false := Bool.eq_false_iff.mpr hint
          have hlt1 := P.macroFree_nonIntrastate_pot_lt h hq.1 hni
          exact Or.inr (heq ▸ hlt1)
      · by_cases hint : k.isIntrastate = true
        · cases k with
          | intrastate e =>
            have hp1 := P.intrastate_preserves_pot h
            exact Or.inr (hp1.symm ▸ hlt)
          | _ => simp [ArcKind.isIntrastate] at hint
        · have hni : k.isIntrastate = false := Bool.eq_false_iff.mpr hint
          exact Or.inr (lexLt_trans (P.macroFree_nonIntrastate_pot_lt h hq.1 hni) hlt)
  rcases hmono p hpmf with ⟨_, hblk⟩ | hlt
  · exact hblk
  · rw [hpeq] at hlt; exact absurd hlt (lexLt_irrefl _)

/-- Equivalence relation of bidirectional blocks on `StateVertex P`. -/
def blockSetoid : Setoid (StateVertex P) where
  r := P.InSameBlock
  iseqv := ⟨P.inSameBlock_refl, P.inSameBlock_symm, P.inSameBlock_trans⟩

/-- Number of bidirectional blocks. -/
noncomputable def numBlocks : ℕ := by
  classical exact Fintype.card (Quotient P.blockSetoid)

/-- Canonical index of each bidirectional block in `Fin P.numBlocks`. -/
noncomputable def blockEquiv : Quotient P.blockSetoid ≃ Fin P.numBlocks := by
  classical exact Fintype.equivFin (Quotient P.blockSetoid)

noncomputable def blockOf (z : StateVertex P) : Fin P.numBlocks :=
  P.blockEquiv (Quotient.mk P.blockSetoid z)

theorem blockOf_eq_iff (x y : StateVertex P) :
    P.blockOf x = P.blockOf y ↔ P.InSameBlock x y := by
  unfold blockOf
  rw [P.blockEquiv.apply_eq_iff_eq, Quotient.eq]
  rfl

/-- Well-defined potential of each bidirectional block. -/
noncomputable def blockPot (B : Fin P.numBlocks) : ℕ × ℝ :=
  Quotient.lift P.statePot (fun _ _ h => P.inSameBlock_preserves_pot h) (P.blockEquiv.symm B)

theorem blockPot_blockOf (z : StateVertex P) : P.blockPot (P.blockOf z) = P.statePot z := by
  unfold blockPot blockOf
  rw [Equiv.symm_apply_apply]; rfl

/-- The macro-free block quotient `Digraph` on `Fin P.numBlocks` vertices. -/
noncomputable def blockQuotientDigraph : Digraph := by
  classical
  let adjFn : Fin P.numBlocks → List (Fin P.numBlocks) := fun B =>
    (List.finRange P.numBlocks).filter fun C =>
      decide (B ≠ C ∧ ∃ x y : StateVertex P, ∃ k : ArcKind G.m,
        P.blockOf x = B ∧ P.blockOf y = C ∧ P.HasArc x y k ∧ k.isMacro = false)
  exact
    { k := P.numBlocks
      l := ∑ B : Fin P.numBlocks, (adjFn B).length
      adj := adjFn
      adj_sum_len := le_refl _ }

theorem mem_blockQuotient_adj_iff (B C : Fin P.numBlocks) :
    C ∈ P.blockQuotientDigraph.adj B ↔
      B ≠ C ∧ ∃ x y : StateVertex P, ∃ k : ArcKind G.m,
        P.blockOf x = B ∧ P.blockOf y = C ∧ P.HasArc x y k ∧ k.isMacro = false := by
  classical
  change C ∈ (List.finRange P.numBlocks).filter (fun C =>
      decide (B ≠ C ∧ ∃ x y : StateVertex P, ∃ k : ArcKind G.m,
        P.blockOf x = B ∧ P.blockOf y = C ∧ P.HasArc x y k ∧ k.isMacro = false)) ↔ _
  rw [List.mem_filter]
  simp

/-- Every arc of the macro-free block quotient strictly increases `blockPot`, so the
quotient graph is a DAG (`IsDAG`)! -/
theorem blockQuotient_isDAG : P.blockQuotientDigraph.IsDAG := by
  have harc_lt : ∀ B C : Fin P.blockQuotientDigraph.k, C ∈ P.blockQuotientDigraph.adj B →
      LexLt (P.blockPot B) (P.blockPot C) := by
    intro B C hBC
    obtain ⟨hne, x, y, k, hxB, hyC, harc, hnm⟩ := (P.mem_blockQuotient_adj_iff B C).mp hBC
    have hni : k.isIntrastate = false := by
      cases hk : k.isIntrastate with
      | false => rfl
      | true =>
        cases k with
        | intrastate e =>
          exfalso; apply hne
          rw [← hxB, ← hyC, P.blockOf_eq_iff]
          exact Relation.ReflTransGen.single ⟨e, harc⟩
        | _ => simp [ArcKind.isIntrastate] at hk
    rw [← hxB, ← hyC, P.blockPot_blockOf, P.blockPot_blockOf]
    exact P.macroFree_nonIntrastate_pot_lt harc hnm hni
  have hwalk_lt : ∀ {B C : Fin P.blockQuotientDigraph.k} (p : P.blockQuotientDigraph.Walk B C),
      0 < p.edges → LexLt (P.blockPot B) (P.blockPot C) := by
    intro B C p hp
    induction p with
    | nil _ => simp [Digraph.Walk.edges] at hp
    | cons h rest ih =>
      rename_i A B' C'
      have h1 := harc_lt A B' h
      cases rest with
      | nil _ => exact h1
      | cons h' rest' =>
        exact lexLt_trans h1 (ih (by simp [Digraph.Walk.edges]))
  intro B p
  by_contra hne
  have hpos : 0 < p.edges := by omega
  exact lexLt_irrefl (P.blockPot B) (hwalk_lt p hpos)

end RadialParams

end SSSP.Local
