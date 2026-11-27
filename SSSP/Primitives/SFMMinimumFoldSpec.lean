import SSSP.Primitives.SFMMinimumFoldCorrectness

/-! Mathematical minimum characterization used for descriptor-cache
correctness. These routines are erased references, not executed minima. -/
set_option autoImplicit false
namespace SSSP.Primitives

private theorem minimumWordFold_some {k : ℕ} (read : ℕ→Option (KeyEntry k))
    (cursor count : ℕ) (seed : KeyEntry k)
    (valid : ∀ j,cursor≤j → j<cursor+count → ∃ value,read j=some value) :
    ∃ result,minimumWordFoldReference read cursor count (some seed)=some result ∧
      result≤seed ∧
      (∀ j value,cursor≤j → j<cursor+count → read j=some value → result≤value) ∧
      (result=seed ∨ ∃ j,cursor≤j ∧ j<cursor+count ∧ read j=some result) := by
  induction count generalizing cursor seed with
  | zero =>
    refine ⟨seed,rfl,le_rfl,?_,Or.inl rfl⟩
    intro j value hj hi
    omega
  | succ count ih =>
    obtain ⟨candidate,hcandidate⟩ := valid cursor le_rfl (by omega)
    obtain ⟨result,run,lower,others,witness⟩ := ih (cursor+1) (min seed candidate)
      (fun j hj hi=>valid j (by omega) (by omega))
    refine ⟨result,?_,lower.trans (min_le_left _ _),?_,?_⟩
    · simpa only [minimumWordFoldReference,hcandidate] using run
    · intro j value hj hi he
      by_cases first : j=cursor
      · subst j
        have hv : value=candidate := Option.some.inj (he.symm.trans hcandidate)
        subst value
        exact lower.trans (min_le_right _ _)
      · exact others j value (by omega) (by omega) he
    · rcases witness with equal|⟨j,hj,hi,he⟩
      · by_cases chosen : seed≤candidate
        · exact Or.inl (equal.trans (min_eq_left chosen))
        · exact Or.inr ⟨cursor,le_rfl,by omega,by rw [equal,min_eq_right (le_of_not_ge chosen)];exact hcandidate⟩
      · exact Or.inr ⟨j,by omega,by omega,he⟩

/-- The folded descriptor minimum is an input member and is no greater than
every cached key in the scanned interval. -/
theorem minimumWordFold_none_spec {k : ℕ} (read : ℕ→Option (KeyEntry k))
    (cursor count : ℕ) (positive : 0<count)
    (valid : ∀ j,cursor≤j → j<cursor+count → ∃ value,read j=some value) :
    ∃ result,minimumWordFoldReference read cursor count none=some result ∧
      (∃ j,cursor≤j ∧ j<cursor+count ∧ read j=some result) ∧
      (∀ j value,cursor≤j → j<cursor+count → read j=some value → result≤value) := by
  cases count with
  | zero => omega
  | succ count =>
    obtain ⟨candidate,hcandidate⟩ := valid cursor le_rfl (by omega)
    obtain ⟨result,run,lower,others,witness⟩ := minimumWordFold_some read (cursor+1) count candidate
      (fun j hj hi=>valid j (by omega) (by omega))
    refine ⟨result,?_,?_,?_⟩
    · simpa only [minimumWordFoldReference,hcandidate] using run
    · rcases witness with equal|⟨j,hj,hi,he⟩
      · exact ⟨cursor,le_rfl,by omega,by rw [equal];exact hcandidate⟩
      · exact ⟨j,by omega,by omega,he⟩
    · intro j value hj hi he
      by_cases first : j=cursor
      · subst j
        have hv : value=candidate := Option.some.inj (he.symm.trans hcandidate)
        subst value
        exact lower
      · exact others j value (by omega) (by omega) he

namespace RegisterDyadicState

/-- A nonempty readable physical descriptor always produces a registered
minimum; its denotation is a cached input member and a lower bound for every
cached input key. No real value is decoded by the executed algorithm. -/
theorem foldDescriptorNodes_minimum_spec {capacity slots k : ℕ}
    {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (id : Fin slots) (cursor count : ℕ) (positive : 0<count)
    (bounded : cursor+count≤state.arena.contents.table.written) :
    ∃ best : RegisterKeyEntry k,(state.foldDescriptorNodes id cursor count none bounded).val.2=some best ∧
      (∃ j,cursor≤j ∧ j<cursor+count ∧ cachedDescriptorEntryReference state j=some best.denote) ∧
      (∀ j value,cursor≤j → j<cursor+count → cachedDescriptorEntryReference state j=some value → best.denote≤value) := by
  have valid : ∀ j,cursor≤j → j<cursor+count → ∃ value,cachedDescriptorEntryReference state j=some value := by
    intro j hj hi
    have readable : j<state.arena.contents.table.written := lt_of_lt_of_le hi bounded
    unfold cachedDescriptorEntryReference
    rw [dif_pos readable]
    exact ⟨_,rfl⟩
  obtain ⟨semantic,run,witness,lower⟩ := minimumWordFold_none_spec
    (cachedDescriptorEntryReference state) cursor count positive valid
  have erasure := foldDescriptorNodes_minimum state id cursor count none bounded
  simp only [Option.map_none] at erasure
  rw [run] at erasure
  cases actual : (state.foldDescriptorNodes id cursor count none bounded).val.2 with
  | none => simp only [actual,Option.map_none,reduceCtorEq] at erasure
  | some best =>
    have denote : best.denote=semantic := Option.some.inj (by
      simpa only [actual,Option.map_some] using erasure)
    exact ⟨best,rfl,by simpa only [denote] using witness,by simpa only [denote] using lower⟩

end RegisterDyadicState

end SSSP.Primitives
