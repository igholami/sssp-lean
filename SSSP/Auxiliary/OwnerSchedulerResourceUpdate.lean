import SSSP.Auxiliary.OwnerSchedulerPotential
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

 theorem ownerFamilyResource_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (f : Fin I.F) (sfm sfm' : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hslot : st.familySFM f = some sfm) (c : ℕ)
    (hc : c + splitFindminSFM.remCost sfm' ≤ splitFindminSFM.remCost sfm) :
    (c : ℝ) + ownerSchedulerPotential D cert hmst I
      {st with familySFM := Function.update st.familySFM f (some sfm')} ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost := by
  let old := ownerFamilyRemaining D cert hmst I st
  let st' : OwnerSchedulerState D cert hmst I := {st with familySFM := Function.update st.familySFM f (some sfm')}
  have he : ownerFamilyRemaining D cert hmst I st' = Function.update old f (splitFindminSFM.remCost sfm') := by
    funext g
    by_cases hg : g = f
    · subst g; simp only [ownerFamilyRemaining,st',Function.update_self]
    · simp only [ownerFamilyRemaining,st',old,Function.update_of_ne hg]
  have hsame : Function.update old f (old f) = old := by
    funext g
    by_cases hg : g = f
    · subst g; exact Function.update_self _ _ _
    · exact Function.update_of_ne hg _ _
  have hbefore := Finset.sum_update_of_mem (Finset.mem_univ f) old (old f)
  rw [hsame] at hbefore
  have hafter := Finset.sum_update_of_mem (Finset.mem_univ f) old (splitFindminSFM.remCost sfm')
  rw [← he] at hafter
  have hold : old f = splitFindminSFM.remCost sfm := by simp only [old,ownerFamilyRemaining,hslot]
  have hnat : c + (∑ g : Fin I.F, ownerFamilyRemaining D cert hmst I st' g) ≤
      ∑ g : Fin I.F, ownerFamilyRemaining D cert hmst I st g := by
    change c + (∑ g, ownerFamilyRemaining D cert hmst I st' g) ≤ ∑ g, old g
    omega
  have hreal : (c : ℝ) + ((∑ g : Fin I.F, ownerFamilyRemaining D cert hmst I st' g : ℕ) : ℝ) ≤
      ((∑ g : Fin I.F, ownerFamilyRemaining D cert hmst I st g : ℕ) : ℝ) := by exact_mod_cast hnat
  change (c : ℝ) + (((∑ g : Fin I.F, ownerFamilyRemaining D cert hmst I st' g : ℕ) : ℝ) +
      2 * ∑ a : Fin I.A, ownerLocalPotential D cert hmst I st ghost a) ≤ _
  unfold ownerSchedulerPotential
  linarith

 theorem ownerLocalResource_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (a : Fin I.A) (s s' : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some s)
    (ghost' : GhostState (I.bundle a).onh) (c K : ℝ)
    (hc : c + 2 * evalPot (I.bundle a).onh s' ghost' (fun _ => False) ≤
      2 * evalPot (I.bundle a).onh s (ghost a) (fun _ => False) + K) :
    c + ownerSchedulerPotential D cert hmst I
      {st with localState := Function.update st.localState a (some s')}
      (Function.update ghost a ghost') ≤ ownerSchedulerPotential D cert hmst I st ghost + K := by
  let old := ownerLocalPotential D cert hmst I st ghost
  let st' : OwnerSchedulerState D cert hmst I := {st with localState := Function.update st.localState a (some s')}
  let gs' := Function.update ghost a ghost'
  let value := evalPot (I.bundle a).onh s' ghost' (fun _ => False)
  have he : ownerLocalPotential D cert hmst I st' gs' = Function.update old a value := by
    funext b
    by_cases hb : b = a
    · subst b
      simp only [ownerLocalPotential,st',gs',value,Function.update_self]
    · simp only [ownerLocalPotential,st',gs',old,Function.update_of_ne hb]
  have hsame : Function.update old a (old a) = old := by
    funext b
    by_cases hb : b = a
    · subst b; exact Function.update_self _ _ _
    · exact Function.update_of_ne hb _ _
  have hbefore := Finset.sum_update_of_mem (Finset.mem_univ a) old (old a)
  rw [hsame] at hbefore
  have hafter := Finset.sum_update_of_mem (Finset.mem_univ a) old value
  rw [← he] at hafter
  have hold : old a = evalPot (I.bundle a).onh s (ghost a) (fun _ => False) := by
    simp only [old,ownerLocalPotential,hslot]
  have hsum : c + 2 * ∑ b : Fin I.A, ownerLocalPotential D cert hmst I st' gs' b ≤
      2 * ∑ b : Fin I.A, ownerLocalPotential D cert hmst I st ghost b + K := by
    change c + 2 * ∑ b, ownerLocalPotential D cert hmst I st' gs' b ≤ 2 * ∑ b, old b + K
    dsimp only [value] at hafter
    linarith
  change c + (((∑ f : Fin I.F, ownerFamilyRemaining D cert hmst I st f : ℕ) : ℝ) +
    2 * ∑ b : Fin I.A, ownerLocalPotential D cert hmst I st' gs' b) ≤ _
  unfold ownerSchedulerPotential
  linarith

 theorem ownerLocalCostInv_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (h : OwnerLocalCostInv D cert hmst I st cuts ghost)
    (a : Fin I.A) (s' : OwnerLocalState D cert hmst I a) (cuts' : Finset ℕ)
    (ghost' : GhostState (I.bundle a).onh)
    (hs : StructInv (I.bundle a).onh cuts' s' (fun _ => False))
    (hg : GhostInv (I.bundle a).onh s' ghost' (fun _ => False)) :
    OwnerLocalCostInv D cert hmst I {st with localState := Function.update st.localState a (some s')}
      (Function.update cuts a cuts') (Function.update ghost a ghost') := by
  intro b t ht
  by_cases hb : b = a
  · subst b
    simp only [Function.update_self] at ht ⊢
    cases Option.some.inj ht
    exact ⟨hs,hg⟩
  · simp only [Function.update_of_ne hb] at ht ⊢
    exact h b t ht
end SSSP.Auxiliary
