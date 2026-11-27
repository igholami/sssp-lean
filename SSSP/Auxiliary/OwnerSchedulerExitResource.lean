import SSSP.Auxiliary.OwnerSchedulerVisitCost
import SSSP.Auxiliary.OwnerSchedulerRegistrationCost
import SSSP.Auxiliary.OwnerRegistrationEffects
import SSSP.Auxiliary.OwnerLoggedBudget
import SSSP.Auxiliary.OwnerExternalRelaxation
import SSSP.Auxiliary.OwnerCopyBounds
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerLocalExitResource (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (s : OwnerLocalState D cert hmst I a) : ℝ :=
  ownerEmissionBudget s (fun x => ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)).length)

noncomputable def ownerExitResource (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : ℝ :=
  ∑ a : Fin I.A, match st.localState a with
    | none => 0
    | some s => ownerLocalExitResource D cert hmst I a s

theorem ownerExitResource_stateDecrease (I : OwnerSchedulerIndex D cert hmst)
    (st st' : OwnerSchedulerState D cert hmst I)
    (hp : ∀ a, ∃ s, st.localState a = some s)
    (hd : OwnerStateDecrease D cert hmst I st st') :
    ownerExitResource D cert hmst I st' = ownerExitResource D cert hmst I st := by
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨s,hs⟩ := hp a
  obtain ⟨s',hs',he,ht⟩ := hd a s hs
  simp only [hs,hs']
  unfold ownerLocalExitResource ownerEmissionBudget
  rw [he]

/-- The complete actual exit log spends a finite resource assigned once to
physical copies. Native postings preserve all emission arrays. -/
theorem ownerVisitAtomCell_exitResource (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hp : ∀ a, ∃ s, st.localState a = some s)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    (cuts : Finset ℕ) (hiS : StructInv (I.bundle a).onh cuts s (fun _ => False)) :
    let logged := visitNodeLogged (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) lo hi (st.deadline a) none (s, [])
    (((logged.val.2.map (fun ev => ((auxGraph D cert).adj ((I.bundle a).cap.D.proj ev.1)).length)).sum : ℕ) : ℝ) +
      ownerExitResource D cert hmst I (ownerVisitAtomCell D cert hmst I a lo hi st).val ≤
      ownerExitResource D cert hmst I st := by
  let logged := visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (st.deadline a) none (s, [])
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some logged.val.1)}
  have hp1 : ∀ b, ∃ t, st1.localState b = some t := by
    intro b
    by_cases hb : b = a
    · subst b; exact ⟨logged.val.1,Function.update_self _ _ _⟩
    · obtain ⟨t,ht⟩ := hp b
      exact ⟨t,(Function.update_of_ne hb _ _).trans ht⟩
  have hpost := ownerExitResource_stateDecrease D cert hmst I st1
    (ownerProcessEmissionLog D cert hmst I a logged.val.2 st1).val hp1
    (ownerProcessEmissionLog_stateDecrease D cert hmst I a logged.val.2 st1)
  have heq : ownerExitResource D cert hmst I (ownerVisitAtomCell D cert hmst I a lo hi st).val =
      ownerExitResource D cert hmst I st1 := by
    simpa only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hs] using hpost
  have hframe : ownerExitResource D cert hmst I st1 + ownerLocalExitResource D cert hmst I a s =
      ownerExitResource D cert hmst I st + ownerLocalExitResource D cert hmst I a logged.val.1 := by
    unfold ownerExitResource
    have he : (fun b : Fin I.A => match st1.localState b with
        | none => 0 | some t => ownerLocalExitResource D cert hmst I b t) =
        Function.update (fun b : Fin I.A => match st.localState b with
          | none => 0 | some t => ownerLocalExitResource D cert hmst I b t)
          a (ownerLocalExitResource D cert hmst I a logged.val.1) := by
      funext b
      by_cases hb : b = a
      · subst b; simp only [st1,Function.update_self]
      · simp only [st1,Function.update_of_ne hb]
    rw [he,Finset.sum_update_of_mem (Finset.mem_univ a)]
    have hh := Finset.sum_erase_add (Finset.univ : Finset (Fin I.A))
      (fun b : Fin I.A => match st.localState b with
        | none => 0 | some t => ownerLocalExitResource D cert hmst I b t) (Finset.mem_univ a)
    simp only [hs] at hh
    rw [Finset.sdiff_singleton_eq_erase]
    linarith
  have hbudget := visitNodeLogged_weighted_budget (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (st.deadline a) none s cuts hiS
    (fun x => (((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)).length : ℝ))
    (fun _ => Nat.cast_nonneg _)
  dsimp only at ⊢
  rw [heq]
  have hcast : (((logged.val.2.map (fun ev => ((auxGraph D cert).adj ((I.bundle a).cap.D.proj ev.1)).length)).sum : ℕ) : ℝ) =
      (logged.val.2.map (fun ev => (((auxGraph D cert).adj ((I.bundle a).cap.D.proj ev.1)).length : ℝ))).sum := by
    simp only [Nat.cast_list_sum,List.map_map]
    rfl
  rw [hcast]
  change _ + ownerLocalExitResource D cert hmst I a logged.val.1 ≤
    ownerLocalExitResource D cert hmst I a s at hbudget
  linarith

/-- The entire external adjacency resource is finite and linear in the
physical edge count, even before any scheduler correctness theorem. -/
theorem ownerExitResource_le (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) :
    ownerExitResource D cert hmst I st ≤ 8 * (G.m : ℝ) := by
  have hp : ∀ a : Fin I.A,
      (match st.localState a with | none => 0 | some s => ownerLocalExitResource D cert hmst I a s) ≤
      ∑ x : Fin (I.bundle a).cap.D.N,
        (((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)).length : ℝ) := by
    intro a
    cases hs : st.localState a with
    | none => exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    | some t =>
      unfold ownerLocalExitResource ownerEmissionBudget
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
  have hh := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin I.A))) => hp a)
  have hb : (∑ a : Fin I.A, ∑ x : Fin (I.bundle a).cap.D.N,
      (((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)).length : ℝ)) ≤ 8 * (G.m : ℝ) := by
    exact_mod_cast ownerCopy_adjacency_budget_le D cert hmst I
  exact hh.trans hb

/-- The full actual cell trace spends its external work from the one-time
copy resource, leaving a constant cell charge. -/
theorem ownerVisitAtomCell_totalResource_cost (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (hwidth : hi = lo + I.width (I.familyOf a))
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts)
    (hp : ∀ a, ∃ t, st.localState a = some t)
    (s : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some s)
    (hclean : CleanBefore s (I.localRoot a) lo)
    (hclip : ∀ w cp, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
      (ghost a).clipPt w = some cp → cp ≤ lo)
    (hlive : ∀ sl ex ps, s.status (I.localRoot a) = .live sl ex ps →
      ((ghost a).clipPt (I.localRoot a)).getD sl = lo ∧ (lo : WithTop ℝ) ≤ st.deadline a) :
    let logged := visitNodeLogged (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) lo hi (st.deadline a) none (s, [])
    let call := ownerVisitAtomCell D cert hmst I a lo hi st
    ∃ lcuts' ghost',
      OwnerLocalCostInv D cert hmst I call.val lcuts' ghost' ∧
      OwnerFamilySFMInv D cert hmst I call.val fcuts ∧
      (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val ghost' +
          16043 * ownerExitResource D cert hmst I call.val ≤
        ownerSchedulerPotential D cert hmst I st ghost +
          16043 * ownerExitResource D cert hmst I st + 10032 := by
  obtain ⟨lcuts',ghost',hl',hf',hc⟩ := ownerVisitAtomCell_amortized_cost D cert hmst I
    a lo hi hwidth st lcuts ghost hl fcuts hf s hslot hclean hclip hlive
  have he := ownerVisitAtomCell_exitResource D cert hmst I a lo hi st hp s hslot (lcuts a)
    (hl a s hslot).1
  refine ⟨lcuts',ghost',hl',hf',?_⟩
  dsimp only at hc he ⊢
  nlinarith

/-- Actual run registration preserves the one-time external work resource. -/
theorem ownerRegisterAtom_totalResource_cost (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts)
    (hp : ∀ a, ∃ t, st.localState a = some t)
    (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hslot : st.familySFM f = some sfm)
    (hrun : FamilyPieceValid (fcuts f) (.unreg lo hi : EvalPiece (I.familySize f)))
    (hlo : lo ≤ pos.val) (hhi : pos.val ≤ hi) :
    let call := ownerRegisterAtom D cert hmst I f right z lo hi pos st
    OwnerLocalCostInv D cert hmst I call.val.2 lcuts ghost ∧
    OwnerFamilySFMInv D cert hmst I call.val.2
      (Function.update fcuts f (familySplitCuts (fcuts f) lo hi pos.val)) ∧
    (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val.2 ghost +
        16043 * ownerExitResource D cert hmst I call.val.2 ≤
      ownerSchedulerPotential D cert hmst I st ghost +
        16043 * ownerExitResource D cert hmst I st + 33000 := by
  obtain ⟨hl',hf',hc⟩ := ownerRegisterAtom_amortized_cost D cert hmst I
    f right z lo hi pos st lcuts ghost hl fcuts hf sfm hslot hrun hlo hhi
  have he := ownerExitResource_stateDecrease D cert hmst I st
    (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 hp
    (ownerRegisterAtom_stateDecrease D cert hmst I f right z lo hi pos st)
  refine ⟨hl',hf',?_⟩
  rw [he]
  linarith

end SSSP.Auxiliary
