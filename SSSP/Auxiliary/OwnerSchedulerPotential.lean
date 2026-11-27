import SSSP.Auxiliary.OwnerSchedulerStepCost
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

abbrev OwnerCostGhosts (I : OwnerSchedulerIndex D cert hmst) :=
  ∀ a : Fin I.A, GhostState (I.bundle a).onh

def OwnerLocalCostInv (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) : Prop :=
  ∀ a s, st.localState a = some s →
    StructInv (I.bundle a).onh (cuts a) s (fun _ => False) ∧
    GhostInv (I.bundle a).onh s (ghost a) (fun _ => False)

noncomputable def ownerLocalPotential (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (a : Fin I.A) : ℝ :=
  match st.localState a with
  | none => 0
  | some s => evalPot (I.bundle a).onh s (ghost a) (fun _ => False)

noncomputable def ownerFamilyRemaining (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F) : ℕ :=
  match st.familySFM f with
  | none => 0
  | some sfm => splitFindminSFM.remCost sfm

noncomputable def ownerSchedulerPotential (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I) : ℝ :=
  (∑ f : Fin I.F, ownerFamilyRemaining D cert hmst I st f : ℕ) +
    2 * ∑ a : Fin I.A, ownerLocalPotential D cert hmst I st ghost a

 theorem ownerSchedulerPotential_nonneg (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (h : OwnerLocalCostInv D cert hmst I st cuts ghost) :
    0 ≤ ownerSchedulerPotential D cert hmst I st ghost := by
  have hl : ∀ a, 0 ≤ ownerLocalPotential D cert hmst I st ghost a := by
    intro a
    unfold ownerLocalPotential
    cases hs : st.localState a with
    | none => exact le_refl _
    | some s => exact evalPot_nonneg _ (h a s hs).1
  have hsum : 0 ≤ ∑ a : Fin I.A, ownerLocalPotential D cert hmst I st ghost a :=
    Finset.sum_nonneg (fun a _ => hl a)
  unfold ownerSchedulerPotential
  positivity

 theorem ownerCostInv_local_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (h : OwnerLocalCostInv D cert hmst I st cuts ghost)
    (a : Fin I.A) (s : OwnerLocalState D cert hmst I a)
    (hs : StructInv (I.bundle a).onh (cuts a) s (fun _ => False))
    (hg : GhostInv (I.bundle a).onh s (ghost a) (fun _ => False)) :
    OwnerLocalCostInv D cert hmst I {st with localState := Function.update st.localState a (some s)} cuts ghost := by
  intro b t ht
  by_cases hb : b = a
  · subst b
    simp only [Function.update_self] at ht
    cases Option.some.inj ht
    exact ⟨hs,hg⟩
  · exact h b t (by simpa only [Function.update_of_ne hb] using ht)

 theorem ownerLocalPotential_update_mono (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (a : Fin I.A) (s s' : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some s)
    (hpot : evalPot (I.bundle a).onh s' (ghost a) (fun _ => False) ≤
      evalPot (I.bundle a).onh s (ghost a) (fun _ => False)) :
    ∀ b, ownerLocalPotential D cert hmst I
      {st with localState := Function.update st.localState a (some s')} ghost b ≤
      ownerLocalPotential D cert hmst I st ghost b := by
  intro b
  by_cases hb : b = a
  · subst b
    simpa only [ownerLocalPotential,Function.update_self,hslot] using hpot
  · simp only [ownerLocalPotential,Function.update_of_ne hb,le_refl]

 theorem ownerPostPending_localState (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) (value : ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (s : OwnerLocalState D cert hmst I (I.atomOfVertex v hv))
    (hs : st.localState (I.atomOfVertex v hv) = some s) :
    (ownerPostPending D cert hmst I v value st).val.localState =
      Function.update st.localState (I.atomOfVertex v hv)
        (some (decreaseLeaf (I.native v hv) (value : WithTop ℝ) s).val) := by
  simp only [ownerPostPending,dif_pos hv,Comp.bind_val',Comp.emit_val,hs]
  cases hr : st.registered (I.atomOfVertex v hv)
  · simp only [hr,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
    cases hf : st.familySFM (I.familyOf (I.atomOfVertex v hv)) <;> rfl
  · rfl

 theorem ownerPostPending_localPotential_mono (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (cuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (h : OwnerLocalCostInv D cert hmst I st cuts ghost) :
    ∀ b, ownerLocalPotential D cert hmst I (ownerPostPending D cert hmst I v value st).val ghost b ≤
      ownerLocalPotential D cert hmst I st ghost b := by
  by_cases hv : v ≠ auxRoot D cert
  · cases hs : st.localState (I.atomOfVertex v hv) with
    | none =>
      simp only [ownerPostPending,dif_pos hv,Comp.bind_val',Comp.emit_val,hs,Comp.pure_val]
      exact fun _ => le_refl _
    | some s =>
      have hp := decreaseLeaf_ghost_pot (h _ s hs).1 (h _ s hs).2 (I.native v hv) (value : WithTop ℝ)
      have hu := ownerLocalPotential_update_mono D cert hmst I st ghost _ s _ hs hp.2
      intro b
      unfold ownerLocalPotential
      rw [ownerPostPending_localState D cert hmst I v hv value st s hs]
      exact hu b
  · have he : (ownerPostPending D cert hmst I v value st).val = st := by
      simp only [ownerPostPending,dif_neg hv,Comp.pure_val]
    rw [he]
    exact fun _ => le_refl _

 theorem ownerPostPending_localCostInv (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (cuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (h : OwnerLocalCostInv D cert hmst I st cuts ghost) :
    OwnerLocalCostInv D cert hmst I (ownerPostPending D cert hmst I v value st).val cuts ghost := by
  by_cases hv : v ≠ auxRoot D cert
  · cases hs : st.localState (I.atomOfVertex v hv) with
    | none =>
      simpa only [ownerPostPending,dif_pos hv,Comp.bind_val',Comp.emit_val,hs,Comp.pure_val] using h
    | some s =>
      have hd := decreaseLeaf_spec (h _ s hs).1 (I.native v hv) (value : WithTop ℝ)
      have hg := (decreaseLeaf_ghost_pot (h _ s hs).1 (h _ s hs).2 (I.native v hv) (value : WithTop ℝ)).1
      have hu := ownerCostInv_local_update D cert hmst I st cuts ghost h _ _ hd.1 hg
      intro a t ht
      exact hu a t (by rw [ownerPostPending_localState D cert hmst I v hv value st s hs] at ht; exact ht)
  · simpa only [ownerPostPending,dif_neg hv,Comp.pure_val] using h
 theorem ownerPostPending_familyRemaining_mono (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (cuts : ∀ f : Fin I.F, Finset ℕ) (h : OwnerFamilySFMInv D cert hmst I st cuts) :
    ∀ f, ownerFamilyRemaining D cert hmst I (ownerPostPending D cert hmst I v value st).val f ≤
      ownerFamilyRemaining D cert hmst I st f := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val',Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => exact fun _ => le_refl _
    | some localSt =>
      simp only [Comp.bind_val',Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      cases hr : st.registered a
      · simp only [hr,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        cases hf : st.familySFM (I.familyOf a) with
        | none => exact fun _ => le_refl _
        | some fm =>
          let query := (⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩ : Fin (I.bundle a).cap.D.N)
          let key := (splitFindminSFM.findMin localSt'.sfm query).val
          have hrem := (splitFindminSFM.decrease_cost fm (st.familyKeys (I.familyOf a))
            (cuts (I.familyOf a)) (I.familyPos a) key.key (h.vc _) (h.valid _ fm hf)).2
          simp only [Comp.bind_val',Comp.emitN_val,KeyEntry.compWithTopMin_val]
          dsimp only [a,localSt',query,key] at hrem hf ⊢
          intro f
          by_cases he : f = I.familyOf (I.atomOfVertex v hv)
          · subst f
            simpa only [ownerFamilyRemaining,Function.update_self,hf] using hrem
          · simp only [ownerFamilyRemaining,Function.update_of_ne he,le_refl]
      · exact fun _ => le_refl _
  · exact fun _ => le_refl _

 theorem ownerPostPending_potential_mono (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts) :
    ownerSchedulerPotential D cert hmst I (ownerPostPending D cert hmst I v value st).val ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost := by
  have hlp := ownerPostPending_localPotential_mono D cert hmst I v value st lcuts ghost hl
  have hfp := ownerPostPending_familyRemaining_mono D cert hmst I v value st fcuts hf
  have hsuml := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin I.A))) => hlp a)
  have hsumf := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Fin I.F))) => hfp f)
  have hsumfR : ((∑ f : Fin I.F, ownerFamilyRemaining D cert hmst I
      (ownerPostPending D cert hmst I v value st).val f : ℕ) : ℝ) ≤
      ((∑ f : Fin I.F, ownerFamilyRemaining D cert hmst I st f : ℕ) : ℝ) := by
    exact_mod_cast hsumf
  unfold ownerSchedulerPotential
  linarith

 theorem ownerPostPending_amortized_cost (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts) :
    ((ownerPostPending D cert hmst I v value st).cost : ℝ) +
      ownerSchedulerPotential D cert hmst I (ownerPostPending D cert hmst I v value st).val ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost + 16000 := by
  have hs : OwnerLocalStructural D cert hmst I st :=
    fun a s hs => ⟨lcuts a,ghost a,(hl a s hs).1,(hl a s hs).2⟩
  have hc : ((ownerPostPending D cert hmst I v value st).cost : ℝ) ≤ 16000 := by
    exact_mod_cast ownerPostPending_cost D cert hmst I v value st hs fcuts hf
  have hp := ownerPostPending_potential_mono D cert hmst I v value st lcuts ghost hl fcuts hf
  linarith

end SSSP.Auxiliary
