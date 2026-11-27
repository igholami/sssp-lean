import SSSP.Primitives.RegisterKeyEntry
import SSSP.Model.RegisterPrimitives

/-! Lexicographic operations on retained signed key registers.
The semantic `KeyEntry` order appears only in proofs. Runtime comparison uses
signed payload operations and an actual bounded-word index comparison.
-/
set_option autoImplicit false
namespace SSSP.Primitives.RegisterKeyEntry
open SSSP.Model

@[simp] theorem denote_key {k : ℕ} (entry : RegisterKeyEntry k) :
    entry.denote.key = denoteWithTop entry.value := by
  cases entry with
  | mk value idx => cases value <;> rfl

noncomputable def compLe {k : ℕ} (a b : RegisterKeyEntry k) : Comp Bool :=
  Comp.bind (Comp.emit .call ()) fun _ =>
  Comp.bind (Comp.optionSignedLt a.value b.value) fun less =>
  Comp.bind (Comp.emit .branch less) fun less =>
    if less then Comp.pure true else
      Comp.bind (Comp.emit .call ()) fun _ =>
      Comp.bind (Comp.optionSignedLt b.value a.value) fun greater =>
      Comp.bind (Comp.emit .branch greater) fun greater =>
        if greater then Comp.pure false
        else Comp.emit .wordCmp (decide (a.idx.val ≤ b.idx.val))

theorem compLe_val {k : ℕ} (a b : RegisterKeyEntry k) :
    (compLe a b).val = true ↔ a.denote ≤ b.denote := by
  have ha := Comp.optionSignedLt_val a.value b.value
  have hb := Comp.optionSignedLt_val b.value a.value
  by_cases hab : denoteWithTop a.value < denoteWithTop b.value
  · have hlt : (Comp.optionSignedLt a.value b.value).val = true := ha.mpr hab
    simp only [compLe, Comp.bind_val', Comp.emit_val, hlt, ite_true,
      Comp.pure_val, true_iff]
    exact Or.inl (by simpa only [denote_key] using hab)
  · have hlt : (Comp.optionSignedLt a.value b.value).val = false :=
      Bool.eq_false_iff.mpr (fun h => hab (ha.mp h))
    by_cases hba : denoteWithTop b.value < denoteWithTop a.value
    · have hgt : (Comp.optionSignedLt b.value a.value).val = true := hb.mpr hba
      simp only [compLe, Comp.bind_val', Comp.emit_val, hlt, hgt, Bool.false_eq_true,
        ite_false, ite_true, Comp.pure_val, false_iff]
      intro h
      have hkey : a.denote.key ≤ b.denote.key := h.elim le_of_lt (fun he => he.1.le)
      exact not_le_of_gt hba (by simpa only [denote_key] using hkey)
    · have hgt : (Comp.optionSignedLt b.value a.value).val = false :=
        Bool.eq_false_iff.mpr (fun h => hba (hb.mp h))
      have he : a.denote.key = b.denote.key := by
        simp only [denote_key]
        exact le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
      simp only [compLe, Comp.bind_val', Comp.emit_val, hlt, hgt, Bool.false_eq_true,
        ite_false, decide_eq_true_eq, KeyEntry.le_iff, he, lt_self_iff_false, false_or,
        true_and]
      rfl

theorem compLe_cost {k : ℕ} (a b : RegisterKeyEntry k) :
    (compLe a b).cost ≤ 15 := by
  have ha := Comp.optionSignedLt_cost_le a.value b.value
  have hb := Comp.optionSignedLt_cost_le b.value a.value
  cases hl : (Comp.optionSignedLt a.value b.value).val <;>
    cases hg : (Comp.optionSignedLt b.value a.value).val <;>
    simp [compLe, Comp.bind_cost', hl, hg] <;> omega

/-- Copy the payload's real registers and the position word. No whole-record
`realCopy` or generic one-cell write stands for a compound key. -/
noncomputable def copy {k : ℕ} (entry : RegisterKeyEntry k) : Comp (RegisterKeyEntry k) :=
  Comp.bind (Comp.emit .call ()) fun _ =>
  Comp.bind (Comp.optionSignedCopy entry.value) fun payload =>
  Comp.bind (Comp.emit .wordAdd (⟨entry.idx.val + 0, by simpa using entry.idx.isLt⟩ : Fin k))
    fun index => Comp.pure ⟨payload, index⟩

theorem copy_val {k : ℕ} (entry : RegisterKeyEntry k) : (copy entry).val = entry := by
  simp only [copy, Comp.bind_val', Comp.emit_val, Comp.optionSignedCopy_val,
    Comp.pure_val, Nat.add_zero]

theorem copy_cost {k : ℕ} (entry : RegisterKeyEntry k) : (copy entry).cost ≤ 5 := by
  have h := Comp.optionSignedCopy_cost_le entry.value
  simp only [copy, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.pure_cost]
  omega

noncomputable def compMin {k : ℕ} (a b : RegisterKeyEntry k) : Comp (RegisterKeyEntry k) :=
  Comp.bind (Comp.emit .call ()) fun _ =>
  Comp.bind (compLe a b) fun chooseLeft =>
  Comp.bind (Comp.emit .branch chooseLeft) fun chooseLeft =>
  Comp.bind (Comp.emit .call ()) fun _ =>
    if chooseLeft then copy a else copy b

theorem compMin_val {k : ℕ} (a b : RegisterKeyEntry k) :
    (compMin a b).val.denote = min a.denote b.denote := by
  by_cases h : (compLe a b).val = true
  · simp only [compMin, Comp.bind_val', Comp.emit_val, h, ite_true, copy_val]
    exact (min_eq_left ((compLe_val a b).mp h)).symm
  · have hf : (compLe a b).val = false := Bool.eq_false_iff.mpr h
    simp only [compMin, Comp.bind_val', Comp.emit_val, hf, Bool.false_eq_true,
      ite_false, copy_val]
    exact (min_eq_right (le_of_not_ge (fun hle => h ((compLe_val a b).mpr hle)))).symm

theorem compMin_cost {k : ℕ} (a b : RegisterKeyEntry k) : (compMin a b).cost ≤ 23 := by
  have hc := compLe_cost a b
  have ha := copy_cost a
  have hb := copy_cost b
  cases h : (compLe a b).val <;>
    simp [compMin, Comp.bind_cost', h] <;> omega

end SSSP.Primitives.RegisterKeyEntry
