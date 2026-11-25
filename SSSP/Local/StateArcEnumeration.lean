import SSSP.Local.StateGraph
set_option autoImplicit false
namespace SSSP.Local.RadialParams
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

theorem edgeTarget_unique : ∀ (x y₁ y₂ : StateVertex P) (k₁ k₂ : ArcKind G.m),
    P.HasArc x y₁ k₁ → P.HasArc x y₂ k₂ →
    P.statePhys y₁ = P.statePhys y₂ →
    (∃ e, (k₁ = .intrastate e ∨ k₁ = .nearTransfer e ∨ k₁ = .farTransfer e ∨
           k₁ = .pivotRadial e ∨ k₁ = .macroReset e) ∧
          (k₂ = .intrastate e ∨ k₂ = .nearTransfer e ∨ k₂ = .farTransfer e ∨
           k₂ = .pivotRadial e ∨ k₂ = .macroReset e)) →
    y₁ = y₂ ∧ k₁ = k₂  := by
  classical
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
end SSSP.Local.RadialParams
