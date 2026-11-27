import SSSP.Primitives.RetainedScalarArray
import Mathlib.Tactic

/-! Erased invariant for a backward scan of a tour. Every visit overwrites its
vertex's position, so the final stored positions are the first occurrences.
No function defined in this module supplies runtime table contents. -/
set_option autoImplicit false
namespace SSSP.Primitives

def ReverseOccurrenceInvariant {vertices count : ℕ} (tour : Fin count→ℕ)
    (remaining : ℕ) (positions : Fin vertices→ℕ) : Prop :=
  ∀v,positions v≤count ∧
    (∀inside : positions v<count,tour ⟨positions v,inside⟩=v.val) ∧
    ∀p : Fin count,remaining≤p.val→tour p=v.val→positions v≤p.val

theorem ReverseOccurrenceInvariant.initial {vertices count : ℕ} (tour : Fin count→ℕ) :
    ReverseOccurrenceInvariant tour count (fun _ : Fin vertices=>count) :=by
  intro v
  refine ⟨le_refl _,?_,?_⟩
  · intro inside;change count<count at inside;omega
  · intro p after same;have inside:=p.isLt;omega

theorem ReverseOccurrenceInvariant.overwrite {vertices count : ℕ}
    {tour : Fin count→ℕ} {remaining : ℕ} {positions : Fin vertices→ℕ}
    (invariant : ReverseOccurrenceInvariant tour remaining positions)
    (index : Fin count) (previous : index.val+1=remaining) (vertex : Fin vertices)
    (visited : tour index=vertex.val) :
    ReverseOccurrenceInvariant tour index.val (Function.update positions vertex index.val) :=by
  intro v
  by_cases same : v=vertex
  · subst v
    simp only [Function.update_self]
    exact ⟨index.isLt.le,fun _=>visited,fun p after _=>after⟩
  · simp only [Function.update_of_ne same]
    refine ⟨(invariant v).1,(invariant v).2.1,?_⟩
    intro p after hit
    have different : p.val≠index.val :=by
      intro equal
      have eqIndex : p=index :=Fin.ext equal
      rw [eqIndex,visited] at hit
      exact same (Fin.ext hit.symm)
    apply (invariant v).2.2 p (by omega) hit

/-- Once the scan is complete, coverage supplies a valid, earliest position. -/
theorem ReverseOccurrenceInvariant.complete {vertices count : ℕ}
    {tour : Fin count→ℕ} {positions : Fin vertices→ℕ}
    (invariant : ReverseOccurrenceInvariant tour 0 positions)
    (covered : ∀v : Fin vertices,∃p : Fin count,tour p=v.val) (v : Fin vertices) :
    ∃inside : positions v<count,tour ⟨positions v,inside⟩=v.val ∧
      ∀p : Fin count,tour p=v.val→positions v≤p.val :=by
  obtain ⟨p,hit⟩:=covered v
  have before:=(invariant v).2.2 p (Nat.zero_le _) hit
  have inside : positions v<count :=lt_of_le_of_lt before p.isLt
  exact ⟨inside,(invariant v).2.1 inside,fun q hq=>(invariant v).2.2 q (Nat.zero_le _) hq⟩
end SSSP.Primitives
