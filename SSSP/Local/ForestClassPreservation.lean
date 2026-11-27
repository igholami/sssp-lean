import SSSP.Local.ForestClassKeep

/-! Suppressing same-class parent chains preserves the class of the nearest
retained ancestor. These are proof lemmas for the actual nearest-ancestor pass. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem forestClassKeep_terminal {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) (u : Fin k) (hu : terminal u=true) :
    forestClassKeep parent terminal classes u=true := by simp [forestClassKeep,hu]

 theorem forestClassKeep_root {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) (u : Fin k) (hu : parent u=none) :
    forestClassKeep parent terminal classes u=true := by cases terminal u <;> simp [forestClassKeep,hu]

 theorem forestClassKeep_false_parent {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) (u : Fin k)
    (hu : forestClassKeep parent terminal classes u=false) :
    ∃p,parent u=some p ∧ classes u=classes p := by
  cases ht : terminal u with
  | true => simp [forestClassKeep,ht] at hu
  | false =>
    cases hp : parent u with
    | none => simp [forestClassKeep,ht,hp] at hu
    | some p =>
      have hc : classes u=classes p := by simpa [forestClassKeep,ht,hp] using hu
      exact ⟨p,rfl,hc⟩

 theorem nearestKept_class {k : ℕ} (raw : RootedForest k)
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ)
    (keep : Fin k → Bool) (hkeep : ∀u,keep u=forestClassKeep raw.parent terminal classes u)
    (nearest : Fin k → Option (Fin k))
    (hrec : ∀u,nearest u=if keep u then some u else (raw.parent u).bind nearest)
    (u v : Fin k) (huv : nearest u=some v) : classes v=classes u := by
  induction hd : raw.depth u using Nat.strong_induction_on generalizing u v with
  | h depth ih =>
    by_cases hk : keep u=true
    · have hh := hrec u
      simp only [hk,if_true] at hh
      have hv : u=v := Option.some.inj (hh.symm.trans huv)
      subst v
      rfl
    · have hf : keep u=false := Bool.eq_false_iff.mpr hk
      have hmark : forestClassKeep raw.parent terminal classes u=false := (hkeep u).symm.trans hf
      obtain ⟨p,hp,hclass⟩ := forestClassKeep_false_parent raw.parent terminal classes u hmark
      have hparent := raw.depth_parent u p hp
      have hlt : raw.depth p<depth := by omega
      have heq : nearest u=nearest p := by simpa only [hf,Bool.false_eq_true,if_false,hp,Option.bind_some] using hrec u
      exact (ih (raw.depth p) hlt p v (heq.symm.trans huv) rfl).trans hclass.symm

end SSSP.Local
