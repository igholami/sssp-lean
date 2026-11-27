import SSSP.Auxiliary.OwnerTemporalInvariant
import SSSP.Auxiliary.OwnerProtectedInitialization
import SSSP.Auxiliary.OwnerRuntimeMetadata
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerTemporal_restrict (I : OwnerSchedulerIndex D cert hmst)
    (m : Fin I.M) (eligible smaller : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (hsub : ∀ a, smaller a → eligible a)
    (hremoved : ∀ a, eligible a → ¬ smaller a → OwnerAtomComplete D cert hmst I st a) :
    OwnerTemporalInvariant D cert hmst I m smaller clock st := by
  classical
  refine {h with ready := fun a ha => h.ready a (hsub a ha), covered := ?_}
  intro a
  by_cases ha : smaller a
  · exact Or.inl ha
  · rcases h.covered a with hb | hb
    · exact Or.inr (hremoved a hb ha)
    · exact Or.inr hb

theorem ownerVisitAtomCell_temporal (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (a : Fin I.A) (ha : I.familyOf a = cell.family) (hea : eligible a)
    (hclock : clock a = cell.left) (hreg : st.registered a = true) :
    let nextClock := Function.update clock a (if (cell.right : WithTop ℝ) ≤ st.deadline a then cell.right else 0)
    let nextEligible := fun b => eligible b ∧ (b ≠ a ∨ (cell.right : WithTop ℝ) ≤ st.deadline a)
    OwnerTemporalInvariant D cert hmst I m nextEligible nextClock
      (ownerVisitAtomCell D cert hmst I a cell.left cell.right st).val := by
  classical
  obtain ⟨s,hs⟩ := h.numeric.storage.local_present a
  have hready : OwnerCellReady D cert hmst I a cell.left (st.deadline a) s := by
    rw [← hclock]
    exact h.ready a hea s hs
  have hw : cell.right = cell.left + I.width (I.familyOf a) := by
    rw [ha]; exact I.activation_width m cell hcell
  have hn := ownerVisitAtomCell_registrationInv D cert hmst I hc m cell hcell clock h.provenance st h.numeric
    a ha hreg s hs hready
  have hg := ownerVisitAtomCell_globalGraph D cert hmst I st m cell (hc.activation_iff m cell |>.mp hcell)
    h.numeric.storage h.graph a ha s hs hready (by rw [← hclock]; exact h.frontiers a s hs) (h.cap a hreg) hw
  have hadv := ownerVisitAtomCell_stateAdvance D cert hmst I a cell.left cell.right hw st s hs hready
  let out := (ownerVisitAtomCell D cert hmst I a cell.left cell.right st).val
  have hdeadline : out.deadline = st.deadline := ownerVisitAtomCell_deadline D cert hmst I a cell.left cell.right st
  have hfront := ownerProtectedFrontiers_preserved D cert hmst I clock h.numeric.storage hadv h.frontiers
  refine ⟨hn.2,hn.1,hg.1,?_,
    ownerVisitAtomCell_readyFor D cert hmst I hc m clock h.provenance cell hcell eligible a ha st h.numeric.storage h.ready s hs hready,?_,?_⟩
  · apply ownerProtectedFrontiers_update_clock D cert hmst I out clock hfront a
    intro after hafter
    split_ifs with hgood
    · exact hg.2 after hafter
    · exact ownerProtectedBefore_zero D cert hmst I a after
  · intro b hb x
    rw [hdeadline]
    have hregistered := ownerVisitAtomCell_registered D cert hmst I a cell.left cell.right st
    exact h.cap b (by rw [← hregistered]; exact hb) x
  · intro b
    by_cases hb : eligible b ∧ (b ≠ a ∨ (cell.right : WithTop ℝ) ≤ st.deadline a)
    · exact Or.inl hb
    · right
      rcases h.covered b with he | he
      · have hba : b = a := by
          by_contra hne
          exact hb ⟨he,Or.inl hne⟩
        subst b
        have hbad : ¬ (cell.right : WithTop ℝ) ≤ st.deadline a := fun hc => hb ⟨he,Or.inr hc⟩
        apply ownerAtomComplete_after_deadline D cert hmst I out a cell.right hg.2
        · intro x
          rw [hdeadline]
          exact h.cap a hreg x
        · rw [hdeadline]
          exact lt_of_not_ge hbad
      · exact ownerAtomComplete_advance D cert hmst I h.numeric.storage hadv b he
end SSSP.Auxiliary
