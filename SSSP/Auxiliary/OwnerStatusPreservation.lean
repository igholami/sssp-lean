import SSSP.Auxiliary.OwnerPostedOffers
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def ownerStatuses (I : OwnerSchedulerIndex D cert hmst) (st : OwnerSchedulerState D cert hmst I) :
    ∀ a : Fin I.A, Option (Fin (I.bundle a).onh.K → EvalNodeStatus (I.bundle a).onh.K) :=
  fun a => (st.localState a).map (fun s => s.status)

private theorem ownerStatuses_decrease_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (a : Fin I.A)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    (x : Fin (I.bundle a).cap.D.N) (value : WithTop ℝ) :
    ownerStatuses D cert hmst I
      {st with localState := Function.update st.localState a (some (decreaseLeaf x value s).val)} =
      ownerStatuses D cert hmst I st := by
  funext b
  by_cases hb : b = a
  · subst b
    simp only [ownerStatuses,Function.update_self,hs,Option.map_some,decreaseLeaf_status_eq]
  · simp only [ownerStatuses,Function.update_of_ne hb]

theorem ownerPostPending_statuses (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    ownerStatuses D cert hmst I (ownerPostPending D cert hmst I v value st).val = ownerStatuses D cert hmst I st := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val',Comp.emit_val]
    cases hslot : st.localState (I.atomOfVertex v hv) with
    | none => rfl
    | some s =>
      simp only [Comp.bind_val',Comp.emit_val]
      have hupdate := ownerStatuses_decrease_update D cert hmst I st (I.atomOfVertex v hv) s hslot (I.native v hv) (value : WithTop ℝ)
      cases hreg : st.registered (I.atomOfVertex v hv)
      · simp only [hreg,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf (I.atomOfVertex v hv)) with
        | none => exact hupdate
        | some fm =>
          simp only [Comp.bind_val',Comp.emitN_val]
          exact hupdate
      · exact hupdate
  · rfl

theorem ownerRegisterAtom_statuses (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    ownerStatuses D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      ownerStatuses D cert hmst I st := by
  simp only [ownerRegisterAtom,Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val]
  cases hfm : st.familySFM f <;>
    simp only [hfm,Comp.bind_val',Comp.emit_val,Comp.pure_val]
  all_goals split_ifs <;> simp_all only [Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,
    Comp.emitN_val,Comp.emit_val,Comp.pure_val,ownerPostPending_statuses]
  all_goals rfl

end SSSP.Auxiliary
