import SSSP.Auxiliary.OwnerActivationLeaseCount
import SSSP.Auxiliary.OwnerEventSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

set_option maxHeartbeats 0 in
theorem ownerRunActivationEvents_lease_count (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (hs : OwnerActivationSequence D cert hmst I events)
    (remaining : List (Fin I.M × OwnerFamilyActivation I.F))
    (pre : List (Fin I.M × OwnerFamilyActivation I.F)) (heq : events = pre ++ remaining)
    (previous : Fin I.M) (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (ht : OwnerTemporalInvariant D cert hmst I previous eligible clock st)
    (hh : OwnerClockHistory D cert hmst I pre eligible clock)
    (ha : OwnerActivePartition D cert hmst I st eligible)
    (hf : OwnerFamilyStateInv D cert hmst I st)
    (hp : OwnerProcessedExact D cert hmst I pre st)
    (horder : ∀ m cell, (m,cell) ∈ remaining → I.markerOrder.idxOf previous ≤ I.markerOrder.idxOf m)
    (rows : OwnerLeaseRows D cert hmst I) (hrows : OwnerLeaseAnnotations D cert hmst I st rows) :
    let final := ownerRunActivationEvents D cert hmst I remaining st
    ∃ rows' clock', OwnerLeaseAnnotations D cert hmst I final rows' ∧
      (ownerHistoryWork D cert hmst (ownerActivationEventsHistory D cert hmst I remaining st) : ℝ) +
        ownerGlobalLeasePotential D cert hmst I rows' clock' ≤
      ownerGlobalLeasePotential D cert hmst I rows clock +
        ownerHistoryRegistrationWeight D cert hmst I (ownerLeaseBirthWeight D cert hmst I)
          (ownerActivationEventsHistory D cert hmst I remaining st) := by
  induction remaining generalizing pre previous eligible clock st rows with
  | nil =>
    refine ⟨rows,clock,hrows,?_⟩
    simp only [ownerActivationEventsHistory,ownerHistoryWork,ownerHistoryRegistrationWeight,
      Nat.cast_zero,zero_add,add_zero,le_refl]
  | cons event rest ih =>
    rcases event with ⟨m,cell⟩
    have hmember : (m,cell) ∈ events := heq ▸ List.mem_append_right pre (List.mem_cons_self ..)
    have hcell := hs.valid m cell hmember
    have hprefix : OwnerActivationLogValid D cert hmst I pre := by
      intro n other hn
      exact hs.valid n other (heq ▸ List.mem_append_left _ hn)
    have hbefore := ownerProcessedExact_before_event D cert hmst I hc events hs pre rest m cell heq st hp
    have hcurrent := ownerTemporal_retarget D cert hmst I previous m eligible clock st ht
      (horder m cell (List.mem_cons_self ..)) hbefore
    have hpairwise := List.pairwise_append.mp (heq ▸ hs.ordered)
    have hprefixorder : ∀ n other, (n,other) ∈ pre → I.markerOrder.idxOf n ≤ I.markerOrder.idxOf m := by
      intro n other hn
      have hrel := hpairwise.2.2 (n,other) hn (m,cell) (List.mem_cons_self ..)
      rcases hrel with hrel | hrel
      · exact hrel.le
      · cases hrel.1
        exact le_refl _
    have hfamilyorder : ∀ n other, (n,other) ∈ pre → other.family = cell.family →
        I.markerOrder.idxOf n < I.markerOrder.idxOf m := by
      intro n other hn hfamily
      have hrel := hpairwise.2.2 (n,other) hn (m,cell) (List.mem_cons_self ..)
      rcases hrel with hrel | hrel
      · exact hrel
      · exact False.elim (hrel.2 hfamily)
    have hleft : ∀ a, eligible a → I.familyOf a = cell.family → clock a = cell.left :=
      ownerClockHistory_next_left D cert hmst I hc pre hprefix eligible clock hh m cell hcell
        (fun n other ho hn => ownerActivationSequence_earlier D cert hmst I events hs pre rest m cell heq n other ho hn)
        hfamilyorder
    have hphase := ownerCursorPhases_initial D cert hmst I cell eligible clock st ha hleft
    obtain ⟨eligible',clock',ht',hphase',houtside,hadvance⟩ :=
      ownerRunActivation_temporal D cert hmst I hc m cell hcell eligible clock st hcurrent hphase hf
    let after := (ownerRunActivation D cert hmst I cell st).val
    obtain ⟨rows1,hrows1,hcount1⟩ := ownerRunActivation_lease_count D cert hmst I hc m cell hcell eligible clock st
      hcurrent hphase hf rows hrows eligible' clock' hphase' (fun a ha => (houtside a ha).1)
    have hright : ∀ a, eligible' a → I.familyOf a = cell.family → clock' a = cell.right := by
      intro a he haf
      apply hphase'.done a
      simpa only [List.append_nil] using hphase'.coverage a he haf
    have hhistory := ownerClockHistory_step D cert hmst I pre eligible eligible' clock clock' hh
      m cell hprefixorder hright houtside
    have hactive := ownerActivation_activePartition D cert hmst I cell eligible clock st ha eligible' clock' hphase' houtside
    have hfamily := ownerRunActivation_familyStateInv D cert hmst I cell st hf
    have hprogress := ownerTemporal_family_before D cert hmst I m eligible' clock' after ht' cell.family cell.right hright
    have hprocessed := ownerProcessedExact_add D cert hmst I pre after ht'.numeric.storage
      (ownerProcessedExact_advance D cert hmst I pre hadvance hp) m cell hprogress
    have heq' : events = (pre ++ [(m,cell)]) ++ rest := by
      simpa only [List.append_assoc,List.singleton_append] using heq
    have horder' : ∀ n other, (n,other) ∈ rest → I.markerOrder.idxOf m ≤ I.markerOrder.idxOf n := by
      intro n other hn
      have hrel := (List.pairwise_cons.mp hpairwise.2.1).1 _ hn
      rcases hrel with hrel | hrel
      · exact hrel.le
      · cases hrel.1
        exact le_refl _
    obtain ⟨rows2,clock2,hrows2,hcount2⟩ := ih (pre ++ [(m,cell)]) heq' m eligible' clock' after
      ht' hhistory hactive hfamily hprocessed horder' rows1 hrows1
    refine ⟨rows2,clock2,hrows2,?_⟩
    simp only [ownerActivationEventsHistory,ownerHistoryWork_append,ownerHistoryRegistrationWeight_append,Nat.cast_add]
    dsimp only [after] at hcount2 ⊢
    linarith

end SSSP.Auxiliary
