import SSSP.Auxiliary.OwnerCellReady
import SSSP.Auxiliary.OwnerFamilySchedule
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerSeedUpperBounds_registered (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerSeedUpperBounds D cert hmst I vs st).val.registered = st.registered := by
  induction vs generalizing st with
  | nil => rfl
  | cons v rest ih => exact (ih _).trans (ownerPostPending_registered D cert hmst I _ _ st)

theorem ownerSeedRootEdges_registered (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerSeedRootEdges D cert hmst I es st).val.registered = st.registered := by
  induction es generalizing st with
  | nil => rfl
  | cons e rest ih => exact (ih _).trans (ownerPostPending_registered D cert hmst I _ _ st)

theorem ownerInitializeFamilies_registered (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerInitializeFamilies D cert hmst I fs st).val.registered = st.registered := by
  induction fs generalizing st with
  | nil => rfl
  | cons f rest ih => exact ih _

theorem ownerInitialize_registered (I : OwnerSchedulerIndex D cert hmst) :
    (ownerInitialize D cert hmst I).val.registered = fun _ => false := by
  simp only [ownerInitialize,Comp.bind_val',Comp.emitN_val,ownerSeedRootEdges_registered,
    ownerSeedUpperBounds_registered,ownerInitializeFamilies_registered,
    (ownerInitializeLocals_familyFields D cert hmst I _ _).2.2.2]
  rfl

/-- Every concretely allocated local state is unopened before the first marker. -/
theorem ownerInitialize_unopened (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hslot : (ownerInitialize D cert hmst I).val.localState a = some localSt) :
    ∀ X, localSt.status X = .unopened := by
  apply ownerInitialize_unregisteredUnopened D cert hmst I a _ localSt hslot
  rw [ownerInitialize_registered]

/-- Actual initialization establishes the zero clipping frontier of every local
state using feasible root and owner-tree offers. -/
theorem ownerInitialize_cellReady (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hslot : (ownerInitialize D cert hmst I).val.localState a = some localSt) :
    OwnerCellReady D cert hmst I a 0 ((ownerInitialize D cert hmst I).val.deadline a) localSt := by
  obtain ⟨cuts,ghost,hs,hg⟩ := ownerInitialize_localStructural D cert hmst I a localSt hslot
  have hf := ownerInitialize_localFeasible D cert hmst I a localSt hslot
  apply ownerCellReady_unopened D cert hmst I a 0 _ localSt cuts hs hf
    (ownerInitialize_unopened D cert hmst I a localSt hslot)
  intro x hx
  have ht := hf.tent_feas x
  rw [ownerRoot_targetDist D cert] at ht
  exact (WithTop.coe_le_coe.mpr (J_aux_nonneg D cert _)).trans ht

/-- Initialization emits no local state; permanent emission begins only in an
actual logged cell visit. -/
theorem ownerInitialize_emitted_top (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hslot : (ownerInitialize D cert hmst I).val.localState a = some localSt) :
    ∀ x, localSt.emitted x = ⊤ := by
  obtain ⟨cuts,ghost,hs,hg⟩ := ownerInitialize_localStructural D cert hmst I a localSt hslot
  intro x
  by_contra h
  have hret := (hs.emit_iff_leaf_ret x).mp h
  rw [ownerInitialize_unopened D cert hmst I a localSt hslot] at hret
  cases hret

end SSSP.Auxiliary
