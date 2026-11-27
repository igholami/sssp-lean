import SSSP.Auxiliary.OwnerTemporalInvariant
import SSSP.Auxiliary.OwnerNoDueSemantics
import SSSP.Auxiliary.OwnerReadyClock
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerRun_position_witness (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (lo hi : ℕ) (a : Fin I.A) (hf : I.familyOf a = f)
    (hl : lo ≤ (I.familyPos a).val) (hh : (I.familyPos a).val ≤ hi) :
    ∃ i : Fin (I.familySize f), lo ≤ i.val ∧ i.val ≤ hi ∧ I.familyOrder f i = a := by
  subst f
  exact ⟨I.familyPos a,hl,hh,I.familyPos_spec a⟩

/-- The actual skipped-run branch advances protected progress and temporal
readiness along with the numeric key frontiers, without modifying runtime state. -/
theorem ownerNoDue_temporal (I : OwnerSchedulerIndex D cert hmst)
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (hcanonical : OwnerCanonicalActivation D cert hmst I m cell)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (lo hi : ℕ)
    (hunreg : ∀ i : Fin (I.familySize cell.family), lo ≤ i.val → i.val ≤ hi →
      st.registered (I.familyOrder cell.family i) = false)
    (hkeys : ∀ i : Fin (I.familySize cell.family), lo ≤ i.val → i.val ≤ hi →
      (cell.right : WithTop ℝ) ≤ st.familyKeys cell.family i) :
    OwnerTemporalInvariant D cert hmst I m eligible
      (ownerAdvanceRunClock D cert hmst I cell.family lo hi cell.right clock) st := by
  have hn := ownerNoDue_registrationInv D cert hmst I m cell hcell clock h.provenance st h.numeric lo hi hunreg hkeys
  refine ⟨hn.2,hn.1,h.graph,?_,?_,h.cap,h.covered⟩
  · intro a s hslot
    unfold ownerAdvanceRunClock
    split_ifs with ha
    · obtain ⟨i,hil,hih,heq⟩ := ownerRun_position_witness D cert hmst I cell.family lo hi a ha.1 ha.2.1 ha.2.2
      subst a
      obtain ⟨cuts,ghost,hstruct,hghost⟩ := h.numeric.structural _ s hslot
      exact ownerFamily_no_due_protected D cert hmst I st m cell hcanonical h.graph.before h.graph.external
        h.graph.base h.numeric.lower lo hi hkeys i hil hih s hslot (hunreg i hil hih) cuts hstruct
        (h.numeric.localFeasible _ s hslot) (h.graph.lifecycle _ s hslot)
    · exact h.frontiers a s hslot
  · apply ownerReadyFor_change_unopened_clock D cert hmst I eligible clock _ st h.ready
      h.numeric.unopened h.numeric.structural h.numeric.localFeasible hn.2.clean
    intro a hchange
    unfold ownerAdvanceRunClock at hchange
    split_ifs at hchange with ha
    · obtain ⟨i,hil,hih,heq⟩ := ownerRun_position_witness D cert hmst I cell.family lo hi a ha.1 ha.2.1 ha.2.2
      rw [← heq]
      exact hunreg i hil hih
    · exact False.elim (hchange rfl)
end SSSP.Auxiliary
