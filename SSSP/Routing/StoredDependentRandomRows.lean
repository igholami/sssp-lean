import SSSP.Routing.SamplePrimitives

/-! Independently sampled dependent rows in one allocated table. The presence
certificate is erased; reading a row never invokes a fallback or a choice. -/
set_option autoImplicit false
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model
open scoped Classical
variable {L : ℕ} {β : Fin L → Type}

structure StoredDependentRowsPrefix (β : Fin L → Type) (k : ℕ) where
  table : (i : Fin L) → Option (β i)
  present : ∀ i : Fin L,i.val<k → (table i).isSome=true

def StoredDependentRowsPrefix.read {k : ℕ} (out : StoredDependentRowsPrefix β k) :
    (i : Fin L) → i.val<k → β i :=
  fun i hi => (out.table i).get (out.present i hi)

def StoredDependentRowsPrefix.write {k : ℕ} (out : StoredDependentRowsPrefix β k)
    (hk : k<L) (row : β ⟨k,hk⟩) : StoredDependentRowsPrefix β (k+1) where
  table := Function.update out.table ⟨k,hk⟩ (some row)
  present := by
    intro i hi
    by_cases he : i=⟨k,hk⟩
    · subst i
      simp
    · rw [Function.update_of_ne he]
      apply out.present i
      have hne : i.val≠k := fun h => he (Fin.ext h)
      omega

noncomputable def independentDependentRows (sample : (i : Fin L) → LVComp (β i)) :
    ∀ k : ℕ,k≤L → LVComp ((i : Fin L) → i.val<k → β i)
  | 0,_ => LVComp.ofComp (Comp.pure fun i hi => False.elim (by omega))
  | k+1,hk =>
    LVComp.seq (independentDependentRows sample k (by omega)) fun prev =>
    LVComp.seq (sample ⟨k,hk⟩) fun row =>
    LVComp.ofComp (Comp.pure fun i hi =>
      if hlt : i.val<k then prev i hlt else
        have he : i=⟨k,hk⟩ := Fin.ext (by dsimp;omega)
        cast (by rw [he]) row)

noncomputable def fillStoredDependentRows (sample : (i : Fin L) → LVComp (β i)) :
    ∀ k : ℕ,k≤L → LVComp (StoredDependentRowsPrefix β k)
  | 0,_ => LVComp.ofComp (Comp.emitN .arrayWrite L
      { table := fun _ => none
        present := by intro i hi;omega })
  | k+1,hk =>
    LVComp.seq (fillStoredDependentRows sample k (by omega)) fun prev =>
    LVComp.seq (sample ⟨k,hk⟩) fun row =>
    LVComp.ofComp (Comp.emit .arrayWrite (prev.write hk row))

noncomputable def sampleStoredDependentRowsPrefix (sample : (i : Fin L) → LVComp (β i))
    (k : ℕ) (hk : k≤L) : LVComp ((i : Fin L) → i.val<k → β i) :=
  LVComp.seq (fillStoredDependentRows sample k hk) fun out =>
    LVComp.ofComp (Comp.pure out.read)

noncomputable def sampleStoredDependentRows (sample : (i : Fin L) → LVComp (β i)) :
    LVComp ((i : Fin L) → i.val<L → β i) :=
  sampleStoredDependentRowsPrefix sample L (le_refl L)

private theorem StoredDependentRowsPrefix.read_write {k : ℕ} (out : StoredDependentRowsPrefix β k)
    (hk : k<L) (row : β ⟨k,hk⟩) :
    (out.write hk row).read = fun i hi =>
      if hlt : i.val<k then out.read i hlt else
        have he : i=⟨k,hk⟩ := Fin.ext (by dsimp;omega)
        cast (by rw [he]) row := by
  funext i hi
  by_cases hlt : i.val<k
  · have hne : i≠⟨k,hk⟩ := by
      intro he
      have hv := congrArg Fin.val he
      change i.val=k at hv
      omega
    simp only [StoredDependentRowsPrefix.read,StoredDependentRowsPrefix.write,hlt,↓reduceDIte,Function.update_of_ne hne]
  · have he : i=⟨k,hk⟩ := Fin.ext (by have := i.isLt;dsimp;omega)
    subst i
    simp only [StoredDependentRowsPrefix.read,StoredDependentRowsPrefix.write,hlt,↓reduceDIte,Function.update_self,Option.get_some,cast_eq]

private theorem fillStoredDependentRows_valPMF (sample : (i : Fin L) → LVComp (β i)) :
    ∀ k (hk : k≤L),
      (valPMF (fillStoredDependentRows sample k hk)).bind
        (fun out => PMF.pure out.read) = valPMF (independentDependentRows sample k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [fillStoredDependentRows,independentDependentRows,valPMF_ofComp,PMF.pure_bind,
      Comp.emitN_val,Comp.pure_val]
    congr 1
    funext i hi
    omega
  | succ k ih =>
    intro hk
    rw [fillStoredDependentRows,independentDependentRows]
    simp only [valPMF_seq,valPMF_ofComp,Comp.emit_val,Comp.pure_val,PMF.bind_bind,PMF.pure_bind]
    simp_rw [StoredDependentRowsPrefix.read_write]
    rw [← ih (by omega)]
    simp only [PMF.bind_bind,PMF.pure_bind]

theorem sampleStoredDependentRowsPrefix_valPMF (sample : (i : Fin L) → LVComp (β i))
    (k : ℕ) (hk : k≤L) :
    valPMF (sampleStoredDependentRowsPrefix sample k hk)=valPMF (independentDependentRows sample k hk) := by
  unfold sampleStoredDependentRowsPrefix
  simp only [valPMF_seq,valPMF_ofComp,Comp.pure_val]
  exact fillStoredDependentRows_valPMF sample k hk

theorem sampleStoredDependentRows_valPMF (sample : (i : Fin L) → LVComp (β i)) :
    valPMF (sampleStoredDependentRows sample)=valPMF (independentDependentRows sample L (le_refl L)) :=
  sampleStoredDependentRowsPrefix_valPMF sample L (le_refl L)

private theorem dependent_seq_expectedCost_constant {α γ : Type} (p : LVComp α) (f : α → LVComp γ)
    (E : ENNReal) (h : ∀ x,LVComp.expectedCost (f x)=E) :
    LVComp.expectedCost (LVComp.seq p f)=LVComp.expectedCost p+E := by
  rw [seq_expectedCost_exact]
  simp_rw [h]
  rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

private theorem fillStoredDependentRows_expectedCost (sample : (i : Fin L) → LVComp (β i)) :
    ∀ k (hk : k≤L),
      LVComp.expectedCost (fillStoredDependentRows sample k hk)=
      LVComp.expectedCost (independentDependentRows sample k hk)+(L+k : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [fillStoredDependentRows,independentDependentRows,LVComp.ofComp_expectedCost,
      Comp.emitN_cost,Comp.pure_cost,Nat.cast_zero,zero_add,Nat.add_zero]
  | succ k ih =>
    intro hk
    rw [fillStoredDependentRows,independentDependentRows]
    have actual : ∀ prev : StoredDependentRowsPrefix β k,
        LVComp.expectedCost (LVComp.seq (sample ⟨k,hk⟩) fun row =>
          LVComp.ofComp (Comp.emit .arrayWrite (prev.write hk row)))=
        LVComp.expectedCost (sample ⟨k,hk⟩)+1 := by
      intro prev
      apply dependent_seq_expectedCost_constant
      intro row
      simp only [LVComp.ofComp_expectedCost,Comp.emit_cost,Nat.cast_one]
    have reference : ∀ prev : (i : Fin L) → i.val<k → β i,
        LVComp.expectedCost (LVComp.seq (sample ⟨k,hk⟩) fun row =>
          LVComp.ofComp (Comp.pure fun (i : Fin L) (hi : i.val<k+1) => if hlt : i.val<k then prev i hlt else
            have he : i=⟨k,hk⟩ := Fin.ext (by dsimp;omega)
            cast (by rw [he]) row))=
        LVComp.expectedCost (sample ⟨k,hk⟩) := by
      intro prev
      rw [dependent_seq_expectedCost_constant _ _ 0 (by intro row; simp only [LVComp.ofComp_expectedCost,Comp.pure_cost,Nat.cast_zero]),add_zero]
    rw [dependent_seq_expectedCost_constant _ _ _ actual,dependent_seq_expectedCost_constant _ _ _ reference,ih]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_succ,Nat.add_assoc,add_assoc,add_left_comm,add_comm]

theorem sampleStoredDependentRowsPrefix_expectedCost (sample : (i : Fin L) → LVComp (β i))
    (k : ℕ) (hk : k≤L) :
    LVComp.expectedCost (sampleStoredDependentRowsPrefix sample k hk)=
      LVComp.expectedCost (independentDependentRows sample k hk)+(L+k : ℕ) := by
  unfold sampleStoredDependentRowsPrefix
  rw [dependent_seq_expectedCost_constant _ _ 0 (by intro out; simp only [LVComp.ofComp_expectedCost,Comp.pure_cost,Nat.cast_zero]),add_zero]
  exact fillStoredDependentRows_expectedCost sample k hk

theorem sampleStoredDependentRows_expectedCost (sample : (i : Fin L) → LVComp (β i)) :
    LVComp.expectedCost (sampleStoredDependentRows sample)=
      LVComp.expectedCost (independentDependentRows sample L (le_refl L))+(2*L : ℕ) := by
  rw [sampleStoredDependentRows,sampleStoredDependentRowsPrefix_expectedCost]
  simp only [two_mul]

end SSSP.Routing
