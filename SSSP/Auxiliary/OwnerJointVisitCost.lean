import SSSP.Auxiliary.OwnerCostReadiness
import SSSP.Auxiliary.OwnerSchedulerCellCost
import SSSP.Auxiliary.OwnerSchedulerPostingCost
import SSSP.Auxiliary.OwnerSchedulerResourceUpdate
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The complete actual cell operation, including logged exits and every native
post, has a telescoping global resource bound. -/
theorem ownerVisitAtomCell_joint_cost (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (hwidth : hi = lo + I.width (I.familyOf a))
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts)
    (s : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some s)
    (hfeas : FeasInv (I.bundle a).onh [(auxRoot D cert,0)] s)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ) (hea : eligible a) (hclock : clock a = lo)
    (hready : OwnerClipReadyFor D cert hmst I eligible clock st ghost)
    (hstorage : OwnerStorageReady D cert hmst I st)
    (hreg : st.registered a = true)
    (hunclipped : OwnerUnregisteredUnclipped D cert hmst I st ghost)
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
      OwnerClipReadyFor D cert hmst I
        (fun b => eligible b ∧ (b ≠ a ∨ (hi : WithTop ℝ) ≤ st.deadline a))
        (Function.update clock a (if (hi : WithTop ℝ) ≤ st.deadline a then hi else 0)) call.val ghost' ∧
      OwnerUnregisteredUnclipped D cert hmst I call.val ghost' ∧
      (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val ghost' ≤
        ownerSchedulerPotential D cert hmst I st ghost + 10032 +
        16043 * ((logged.val.2.map (fun ev => ((auxGraph D cert).adj ((I.bundle a).cap.D.proj ev.1)).length)).sum : ℕ) := by
  let logged := visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (st.deadline a) none (s, [])
  obtain ⟨newcuts,newghost,hfeas',hs',hg',hclean',hclip',hlive',hcost⟩ := ownerCell_local_semantics_amortized D cert hmst I a lo hi
    (st.deadline a) hwidth (lcuts a) s (ghost a) (hl a s hslot).1 (hl a s hslot).2 hfeas hclean hclip hlive
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some logged.val.1)}
  let cuts1 := Function.update lcuts a newcuts
  let ghost1 := Function.update ghost a newghost
  have hl1 : OwnerLocalCostInv D cert hmst I st1 cuts1 ghost1 :=
    ownerLocalCostInv_update D cert hmst I st lcuts ghost hl a logged.val.1 newcuts newghost hs' hg'
  have hf1 : OwnerFamilySFMInv D cert hmst I st1 fcuts := ⟨hf.vc,hf.valid⟩
  have hc1 := ownerLocalResource_update D cert hmst I st ghost a s logged.val.1 hslot newghost
    (logged.cost : ℝ) 10030 hcost
  have hc2 := ownerProcessEmissionLog_amortized_cost D cert hmst I a logged.val.2 st1 cuts1 ghost1 hl1 fcuts hf1
  have hl2 := ownerProcessEmissionLog_localCostInv D cert hmst I a logged.val.2 st1 cuts1 ghost1 hl1
  have hf2 := ownerProcessEmissionLog_familySFMInv D cert hmst I a logged.val.2 st1 fcuts hf1
  have hval : (ownerVisitAtomCell D cert hmst I a lo hi st).val =
      (ownerProcessEmissionLog D cert hmst I a logged.val.2 st1).val := by
    simp only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hslot]
    rfl
  have hcostcall : (ownerVisitAtomCell D cert hmst I a lo hi st).cost =
      1 + (logged.cost + (1 + (ownerProcessEmissionLog D cert hmst I a logged.val.2 st1).cost)) := by
    simp only [ownerVisitAtomCell,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost,hslot]
    rfl
  let nextClock := Function.update clock a (if (hi : WithTop ℝ) ≤ st.deadline a then hi else 0)
  let nextEligible := fun b => eligible b ∧ (b ≠ a ∨ (hi : WithTop ℝ) ≤ st.deadline a)
  have hr1 : OwnerClipReadyFor D cert hmst I nextEligible nextClock st1 ghost1 := by
    intro b hb t ht
    by_cases hba : b = a
    · subst b
      have hcap : (hi : WithTop ℝ) ≤ st.deadline a := hb.2.resolve_left (not_ne_iff.mpr rfl)
      simp only [st1,Function.update_self] at ht
      cases ht
      simpa only [nextClock,ghost1,Function.update_self,if_pos hcap] using And.intro hclip' hlive'
    · simp only [st1,Function.update_of_ne hba] at ht
      simpa only [nextClock,ghost1,Function.update_of_ne hba] using hready b hb.1 t ht
  have hr2 : OwnerClipReadyFor D cert hmst I nextEligible nextClock
      (ownerProcessEmissionLog D cert hmst I a logged.val.2 st1).val ghost1 := by
    apply ownerClipReadyFor_status D cert hmst I nextEligible nextClock st1 _ ghost1
      (ownerStorageReady_local_update D cert hmst I st hstorage a logged.val.1)
      (ownerProcessEmissionLog_statuses D cert hmst I a logged.val.2 st1)
    · intro b t ht sl ex ps h
      exact congrFun (ownerProcessEmissionLog_deadline D cert hmst I a logged.val.2 st1) b
    · exact hr1
  have hu2 : OwnerUnregisteredUnclipped D cert hmst I
      (ownerProcessEmissionLog D cert hmst I a logged.val.2 st1).val ghost1 := by
    intro b hb X
    rw [ownerProcessEmissionLog_registered] at hb
    have hba : b ≠ a := by intro heq; subst b; rw [show st1.registered a = true from hreg] at hb; cases hb
    simpa only [ghost1,Function.update_of_ne hba] using hunclipped b hb X
  refine ⟨cuts1,ghost1,?_,?_,?_,?_,?_⟩
  · rw [hval]; exact hl2
  · rw [hval]; exact hf2
  · rw [hval]; exact hr2
  · rw [hval]; exact hu2
  · rw [hval,hcostcall]
    dsimp only [st1,ghost1,logged] at hc1 hc2 ⊢
    push_cast at hc1 hc2 ⊢
    linarith
theorem ownerVisitAtomCell_joint_totalResource_cost (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (hwidth : hi = lo + I.width (I.familyOf a))
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts)
    (s : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some s)
    (hfeas : FeasInv (I.bundle a).onh [(auxRoot D cert,0)] s)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ) (hea : eligible a) (hclock : clock a = lo)
    (hready : OwnerClipReadyFor D cert hmst I eligible clock st ghost)
    (hstorage : OwnerStorageReady D cert hmst I st)
    (hreg : st.registered a = true)
    (hunclipped : OwnerUnregisteredUnclipped D cert hmst I st ghost)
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
      OwnerClipReadyFor D cert hmst I
        (fun b => eligible b ∧ (b ≠ a ∨ (hi : WithTop ℝ) ≤ st.deadline a))
        (Function.update clock a (if (hi : WithTop ℝ) ≤ st.deadline a then hi else 0)) call.val ghost' ∧
      OwnerUnregisteredUnclipped D cert hmst I call.val ghost' ∧
      (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val ghost' +
          16043 * ownerExitResource D cert hmst I call.val ≤
        ownerSchedulerPotential D cert hmst I st ghost +
          16043 * ownerExitResource D cert hmst I st + 10032 := by
  obtain ⟨lcuts',ghost',hl',hf',hr',hu',hc⟩ := ownerVisitAtomCell_joint_cost D cert hmst I a lo hi hwidth
    st lcuts ghost hl fcuts hf s hslot hfeas eligible clock hea hclock hready hstorage hreg hunclipped hclean hclip hlive
  have he := ownerVisitAtomCell_exitResource D cert hmst I a lo hi st hstorage.local_present s hslot
    (lcuts a) (hl a s hslot).1
  refine ⟨lcuts',ghost',hl',hf',hr',hu',?_⟩
  dsimp only at hc he ⊢
  nlinarith

end SSSP.Auxiliary
