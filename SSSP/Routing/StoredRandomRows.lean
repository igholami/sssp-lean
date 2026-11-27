import SSSP.Routing.SamplePrimitives

/-! Independent sampled rows are written into one allocated option table.
The recursive functional extension is retained only as a distribution reference. -/
set_option autoImplicit false
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model
open scoped Classical

variable {α : Type} {L : ℕ}

noncomputable def independentRows (sample : Fin L → LVComp α) :
    ∀ k : ℕ, k≤L → LVComp (Fin k → α)
  | 0,_ => LVComp.ofComp (Comp.pure fun i => Fin.elim0 i)
  | k+1,hk =>
    LVComp.seq (independentRows sample k (by omega)) fun prev =>
    LVComp.seq (sample ⟨k,hk⟩) fun row =>
    LVComp.ofComp (Comp.pure fun r => if hr : r.val<k then prev ⟨r.val,hr⟩ else row)

noncomputable def fillStoredRandomRows (sample : Fin L → LVComp α) :
    ∀ k : ℕ, k≤L → LVComp (Fin L → Option α)
  | 0,_ => LVComp.ofComp (Comp.emitN .arrayWrite L (fun _ => none))
  | k+1,hk =>
    LVComp.seq (fillStoredRandomRows sample k (by omega)) fun table =>
    LVComp.seq (sample ⟨k,hk⟩) fun row =>
    LVComp.ofComp (Comp.emit .arrayWrite (Function.update table ⟨k,hk⟩ (some row)))

def readStoredRandomPrefix (fallback : α) (table : Fin L → Option α)
    (k : ℕ) (hk : k≤L) : Fin k → α :=
  fun r => (table ⟨r.val,lt_of_lt_of_le r.isLt hk⟩).getD fallback

noncomputable def sampleStoredRows (sample : Fin L → LVComp α) (fallback : α) :
    LVComp (Fin L → α) :=
  LVComp.seq (fillStoredRandomRows sample L (le_refl L)) fun table =>
    LVComp.ofComp (Comp.pure (readStoredRandomPrefix fallback table L (le_refl L)))

theorem fillStoredRandomRows_present (sample : Fin L → LVComp α) :
    ∀ k (hk : k≤L), LVComp.AlwaysCorrect (fillStoredRandomRows sample k hk)
      (fun table => ∀ r : Fin L, r.val<k → (table r).isSome=true) := by
  intro k
  induction k with
  | zero =>
    intro hk
    apply LVComp.ofComp_alwaysCorrect
    intro r hr
    omega
  | succ k ih =>
    intro hk
    rw [fillStoredRandomRows]
    refine LVComp.seq_alwaysCorrect _ _ _ _ (ih (by omega)) ?_
    intro table htable
    refine LVComp.seq_alwaysCorrect _ _ (fun _ => True) _ (fun _ _ => trivial) ?_
    intro row _
    apply LVComp.ofComp_alwaysCorrect
    intro r hr
    by_cases he : r=⟨k,hk⟩
    · subst r
      simp
    · simp only [Comp.emit_val,Function.update_of_ne he]
      exact htable r (by have hne : r.val≠k := fun h => he (Fin.ext h); omega)

private theorem readStoredRandomPrefix_update (fallback : α) (table : Fin L → Option α)
    (row : α) (k : ℕ) (hk : k+1≤L) :
    readStoredRandomPrefix fallback (Function.update table ⟨k,hk⟩ (some row)) (k+1) hk =
      fun r => if hr : r.val<k then
        readStoredRandomPrefix fallback table k (by omega) ⟨r.val,hr⟩ else row := by
  funext r
  by_cases hr : r.val<k
  · have hne : (⟨r.val,lt_of_lt_of_le r.isLt hk⟩ : Fin L)≠⟨k,hk⟩ := by
      intro h
      have hval := congrArg Fin.val h
      change r.val=k at hval
      omega
    simp only [readStoredRandomPrefix,hr,↓reduceDIte,Function.update_of_ne hne]
  · have he : (⟨r.val,lt_of_lt_of_le r.isLt hk⟩ : Fin L)=⟨k,hk⟩ := by
      apply Fin.ext
      change r.val=k
      have := r.isLt
      omega
    simp only [readStoredRandomPrefix,he,Function.update_self,Option.getD_some,hr,↓reduceDIte]

theorem fillStoredRandomRows_valPMF (sample : Fin L → LVComp α) (fallback : α) :
    ∀ k (hk : k≤L),
      (valPMF (fillStoredRandomRows sample k hk)).bind
        (fun table => PMF.pure (readStoredRandomPrefix fallback table k hk)) =
      valPMF (independentRows sample k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [fillStoredRandomRows,independentRows,valPMF_ofComp,PMF.pure_bind,Comp.emitN_val,Comp.pure_val]
    congr 1
    funext r
    exact Fin.elim0 r
  | succ k ih =>
    intro hk
    rw [fillStoredRandomRows,independentRows]
    simp only [valPMF_seq,valPMF_ofComp,Comp.emit_val,Comp.pure_val,PMF.bind_bind,PMF.pure_bind]
    simp_rw [readStoredRandomPrefix_update]
    rw [← ih (by omega)]
    simp only [PMF.bind_bind,PMF.pure_bind]

theorem sampleStoredRows_valPMF (sample : Fin L → LVComp α) (fallback : α) :
    valPMF (sampleStoredRows sample fallback)=valPMF (independentRows sample L (le_refl L)) := by
  unfold sampleStoredRows
  simp only [valPMF_seq,valPMF_ofComp,Comp.pure_val]
  exact fillStoredRandomRows_valPMF sample fallback L (le_refl L)

private theorem seq_expectedCost_constant {β γ : Type} (p : LVComp β) (f : β → LVComp γ)
    (E : ENNReal) (h : ∀ x,LVComp.expectedCost (f x)=E) :
    LVComp.expectedCost (LVComp.seq p f)=LVComp.expectedCost p+E := by
  rw [seq_expectedCost_exact]
  simp_rw [h]
  rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem fillStoredRandomRows_expectedCost (sample : Fin L → LVComp α) :
    ∀ k (hk : k≤L),
      LVComp.expectedCost (fillStoredRandomRows sample k hk)=
      LVComp.expectedCost (independentRows sample k hk)+(L+k : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [fillStoredRandomRows,independentRows,LVComp.ofComp_expectedCost,
      Comp.emitN_cost,Comp.pure_cost,Nat.cast_zero,zero_add,Nat.add_zero]
  | succ k ih =>
    intro hk
    rw [fillStoredRandomRows,independentRows]
    have actual : ∀ table : Fin L → Option α,
        LVComp.expectedCost (LVComp.seq (sample ⟨k,hk⟩) fun row =>
          LVComp.ofComp (Comp.emit .arrayWrite (Function.update table ⟨k,hk⟩ (some row))))=
        LVComp.expectedCost (sample ⟨k,hk⟩)+1 := by
      intro table
      apply seq_expectedCost_constant
      intro row
      simp only [LVComp.ofComp_expectedCost,Comp.emit_cost,Nat.cast_one]
    have reference : ∀ prev : Fin k → α,
        LVComp.expectedCost (LVComp.seq (sample ⟨k,hk⟩) fun row =>
          LVComp.ofComp (Comp.pure fun r : Fin (k+1) =>
            if hr : r.val<k then prev ⟨r.val,hr⟩ else row))=
        LVComp.expectedCost (sample ⟨k,hk⟩) := by
      intro prev
      rw [seq_expectedCost_constant _ _ 0 (by intro row; simp only [LVComp.ofComp_expectedCost,Comp.pure_cost,Nat.cast_zero]),add_zero]
    rw [seq_expectedCost_constant _ _ _ actual,seq_expectedCost_constant _ _ _ reference,ih]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_succ,Nat.add_assoc,add_assoc,add_left_comm,add_comm]

theorem sampleStoredRows_expectedCost (sample : Fin L → LVComp α) (fallback : α) :
    LVComp.expectedCost (sampleStoredRows sample fallback)=
      LVComp.expectedCost (independentRows sample L (le_refl L))+(2*L : ℕ) := by
  unfold sampleStoredRows
  rw [seq_expectedCost_constant _ _ 0 (by intro table; simp only [LVComp.ofComp_expectedCost,Comp.pure_cost,Nat.cast_zero]),add_zero,
    fillStoredRandomRows_expectedCost]
  simp only [two_mul]

end SSSP.Routing
