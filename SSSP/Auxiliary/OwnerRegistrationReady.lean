import SSSP.Auxiliary.OwnerCellReady
import SSSP.Auxiliary.OwnerPostingLocality
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Selecting a finite due family key prepares the actual persistent local state
for its first cell, using its certified pending minimum and empty clip ghosts. -/
theorem ownerRegisterAtom_first_ready (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z time : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (hp : OwnerPendingLower D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st) (hs : OwnerLocalStructural D cert hmst I st)
    (hf : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (hunreg : st.registered (I.familyOrder f pos) = false)
    (hkey : st.familyKeys f pos = (z : WithTop ℝ)) (ht : time ≤ z) :
    let st' := (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2
    ∃ localSt, st'.localState (I.familyOrder f pos) = some localSt ∧
      OwnerCellReady D cert hmst I (I.familyOrder f pos) time (st'.deadline (I.familyOrder f pos)) localSt := by
  obtain ⟨localSt,hslot⟩ := hr.local_present (I.familyOrder f pos)
  obtain ⟨cuts,ghost,hstruct,hghost⟩ := hs _ localSt hslot
  have hlocalkey : st.familyKeys (I.familyOf (I.familyOrder f pos))
      (I.familyPos (I.familyOrder f pos)) = (z : WithTop ℝ) := by
    rw [ownerFamily_key_order]
    exact hkey
  have hclean := ownerPendingLower_cleanBefore D cert hmst I st hp _ localSt hslot hunreg time z ht hlocalkey
  refine ⟨localSt,(ownerRegisterAtom_selected_localState D cert hmst I f right z lo hi pos st).trans hslot,?_⟩
  exact ownerCellReady_unopened D cert hmst I _ time _ localSt cuts hstruct (hf _ localSt hslot)
    (hu _ hunreg localSt hslot) hclean

/-- The selected finite family key has a genuine feasible physical witness;
the resulting lasting deadline therefore covers every local state copy. -/
theorem ownerRegisterAtom_cap_sound (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hk : OwnerFamilyKeysFeasible D cert hmst I st)
    (hkey : st.familyKeys f pos = (z : WithTop ℝ)) :
    ∀ x : Fin (I.bundle (I.familyOrder f pos)).cap.D.N,
      targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
        ((I.bundle (I.familyOrder f pos)).cap.D.proj x) ≤
        (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2.deadline (I.familyOrder f pos) := by
  obtain ⟨u,hu,hz⟩ := hk f pos z hkey
  have hd := congrFun (ownerRegisterAtom_deadline D cert hmst I f right z lo hi pos st) (I.familyOrder f pos)
  rw [Function.update_self] at hd
  intro x
  rw [hd,ownerRoot_targetDist D cert]
  have hdiam := J_aux_le_add_atomTreeWeight D cert hu
    (ownerIndex_local_proj_mem D cert hmst I (I.familyOrder f pos) x)
  rw [I.diameter_eq]
  exact WithTop.coe_le_coe.mpr (by linarith)

end SSSP.Auxiliary
