import SSSP.Auxiliary.OwnerCellProtected
import SSSP.Auxiliary.OwnerStateAdvance
import SSSP.Auxiliary.OwnerStatusPreservation
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerProtectedLives (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a s, st.localState a = some s →
    ProtectedLifecycle (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s

def OwnerProtectedFrontiers (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a s, st.localState a = some s →
    ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s (I.localRoot a) (clock a)

theorem ownerProtectedLives_local_update (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hp : OwnerProtectedLives D cert hmst I st)
    (a : Fin I.A) (s : OwnerLocalState D cert hmst I a)
    (hs : ProtectedLifecycle (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s) :
    OwnerProtectedLives D cert hmst I {st with localState := Function.update st.localState a (some s)} := by
  intro b t ht
  by_cases hb : b = a
  · subst b
    simp only [Function.update_self] at ht
    cases ht
    exact hs
  · simp only [Function.update_of_ne hb] at ht
    exact hp b t ht

theorem ownerProtectedLives_preserved (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (hr : OwnerStorageReady D cert hmst I st)
    (hd : OwnerStateDecrease D cert hmst I st st')
    (hstatus : ownerStatuses D cert hmst I st' = ownerStatuses D cert hmst I st)
    (hp : OwnerProtectedLives D cert hmst I st) : OwnerProtectedLives D cert hmst I st' := by
  intro a s' hs'
  obtain ⟨s,hs⟩ := hr.local_present a
  obtain ⟨after,ha,he,ht⟩ := hd a s hs
  have heq : after = s' := Option.some.inj (ha.symm.trans hs')
  subst after
  have hobs := congrFun hstatus a
  simp only [ownerStatuses,hs,hs',Option.map_some] at hobs
  have hseq := Option.some.inj hobs
  have hl := hp a s hs
  constructor
  · intro y hy hem
    rw [he] at hem ⊢
    exact hl.emitted_exact y hy hem
  · intro X hX y hy hanc
    rw [hseq] at hX
    rw [he]
    exact hl.retired_complete X hX y hy hanc

theorem ownerProtectedFrontiers_preserved (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (clock : Fin I.A → ℝ)
    (hr : OwnerStorageReady D cert hmst I st) (ha : OwnerStateAdvance D cert hmst I st st')
    (hp : OwnerProtectedFrontiers D cert hmst I clock st) :
    OwnerProtectedFrontiers D cert hmst I clock st' := by
  intro a s' hs'
  obtain ⟨s,hs⟩ := hr.local_present a
  obtain ⟨after,hafter,he,ht⟩ := ha a s hs
  have heq : after = s' := Option.some.inj (hafter.symm.trans hs')
  subst after
  exact protectedBefore_preserved (ownerIdealSeeded D cert hmst I a) s s' he (hp a s hs)

theorem ownerProtectedFrontiers_update_clock (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (clock : Fin I.A → ℝ)
    (hp : OwnerProtectedFrontiers D cert hmst I clock st) (a : Fin I.A) (time : ℝ)
    (ha : ∀ s, st.localState a = some s → ProtectedBefore (ownerIdealSeeded D cert hmst I a)
      (I.bundle a).onh s (I.localRoot a) time) :
    OwnerProtectedFrontiers D cert hmst I (Function.update clock a time) st := by
  intro b s hs
  by_cases hb : b = a
  · subst b
    rw [Function.update_self]
    exact ha s hs
  · rw [Function.update_of_ne hb]
    exact hp b s hs

theorem ownerPostOfferList_statuses (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I) :
    ownerStatuses D cert hmst I (ownerPostOfferList D cert hmst I offers st).val = ownerStatuses D cert hmst I st := by
  induction offers generalizing st with
  | nil => rfl
  | cons p rest ih => exact (ih _).trans (ownerPostPending_statuses D cert hmst I _ _ st)

theorem ownerProcessEmissionLog_statuses (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I) :
    ownerStatuses D cert hmst I (ownerProcessEmissionLog D cert hmst I a events st).val = ownerStatuses D cert hmst I st := by
  induction events generalizing st with
  | nil => rfl
  | cons p rest ih => exact (ih _).trans (ownerPostOfferList_statuses D cert hmst I _ st)

/-- The actual logged local visit and all external posts preserve protected
lifecycle globally and complete the selected atom's protected prefix. -/
theorem ownerVisitAtomCell_protected (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hc : OwnerCanonicalActivation D cert hmst I m cell)
    (hbefore : OwnerExactBeforeMarker D cert hmst I st m)
    (hexit : OwnerExternalRelaxed D cert hmst I st) (hbase : OwnerBaseOffersPosted D cert hmst I st)
    (hstorage : OwnerStorageReady D cert hmst I st) (hlife : OwnerProtectedLives D cert hmst I st)
    (a : Fin I.A) (ha : I.familyOf a = cell.family)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    (hready : OwnerCellReady D cert hmst I a cell.left (st.deadline a) s)
    (hprevious : ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s (I.localRoot a) cell.left)
    (hcap : ∀ x, targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ st.deadline a) :
    OwnerProtectedLives D cert hmst I (ownerVisitAtomCell D cert hmst I a cell.left cell.right st).val ∧
      (∀ after, (ownerVisitAtomCell D cert hmst I a cell.left cell.right st).val.localState a = some after →
        ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh after (I.localRoot a) cell.right) := by
  let res := (visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) cell.left cell.right (st.deadline a) none (s,[])).val
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some res.1)}
  have hnode := ownerCell_local_protected D cert hmst I st m cell hc hbefore hexit hbase.1 hbase.2
    a ha s hs hready (hlife a s hs) hprevious hcap
  have hlife1 : OwnerProtectedLives D cert hmst I st1 :=
    ownerProtectedLives_local_update D cert hmst I st hlife a res.1 hnode.1
  have hr1 : OwnerStorageReady D cert hmst I st1 := ownerStorageReady_local_update D cert hmst I st hstorage a res.1
  have hd := ownerProcessEmissionLog_stateDecrease D cert hmst I a res.2 st1
  have hstatus := ownerProcessEmissionLog_statuses D cert hmst I a res.2 st1
  have hlife2 := ownerProtectedLives_preserved D cert hmst I hr1 hd hstatus hlife1
  have hprogress : ∀ after, (ownerProcessEmissionLog D cert hmst I a res.2 st1).val.localState a = some after →
      ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh after (I.localRoot a) cell.right := by
    intro after hafter
    obtain ⟨s',hs',he,ht⟩ := hd a res.1 (Function.update_self _ _ _)
    have heq : s' = after := Option.some.inj (hs'.symm.trans hafter)
    subst s'
    exact protectedBefore_preserved (ownerIdealSeeded D cert hmst I a) res.1 after
      (fun x d h => by simpa only [he] using h) hnode.2
  simpa only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hs] using And.intro hlife2 hprogress

end SSSP.Auxiliary
