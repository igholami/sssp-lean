import SSSP.Auxiliary.OwnerRegistrationSemantics
import SSSP.Auxiliary.OwnerFamilyNoDue
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerAdvanceRunClock (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (lo hi : ℕ) (right : ℝ) (clock : Fin I.A → ℝ) (a : Fin I.A) : ℝ :=
  if I.familyOf a = f ∧ lo ≤ (I.familyPos a).val ∧ (I.familyPos a).val ≤ hi then right else clock a

private theorem familySlot_cast (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (f : Fin I.F) (hf : I.familyOf a = f) :
    (⟨f,Fin.cast (congrArg I.familySize hf) (I.familyPos a)⟩ : Σ f : Fin I.F, Fin (I.familySize f)) =
      ownerFamilySlot D cert hmst I a := by
  subst f
  rfl

/-- The real no-due query's key certificate advances all and only the skipped
unregistered run's clocks, preserving the full semantic invariant. -/
theorem ownerNoDue_registrationInv (I : OwnerSchedulerIndex D cert hmst)
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I m clock)
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerRegistrationInv D cert hmst I clock st)
    (lo hi : ℕ)
    (hunreg : ∀ i : Fin (I.familySize cell.family), lo ≤ i.val → i.val ≤ hi →
      st.registered (I.familyOrder cell.family i) = false)
    (hkeys : ∀ i : Fin (I.familySize cell.family), lo ≤ i.val → i.val ≤ hi →
      (cell.right : WithTop ℝ) ≤ st.familyKeys cell.family i) :
    let nextClock := ownerAdvanceRunClock D cert hmst I cell.family lo hi cell.right clock
    OwnerClockProvenance D cert hmst I m nextClock ∧
      OwnerRegistrationInv D cert hmst I nextClock st := by
  classical
  have hfor : ∀ a, I.familyOf a = cell.family → lo ≤ (I.familyPos a).val →
      (I.familyPos a).val ≤ hi →
      st.registered a = false ∧ (cell.right : WithTop ℝ) ≤
        st.familyKeys (I.familyOf a) (I.familyPos a) := by
    intro a hf hl hh
    let i : Fin (I.familySize cell.family) := Fin.cast (congrArg I.familySize hf) (I.familyPos a)
    have hslot := familySlot_cast D cert hmst I a cell.family hf
    have ha := congrArg (fun p : Σ f : Fin I.F, Fin (I.familySize f) => I.familyOrder p.1 p.2) hslot
    change I.familyOrder cell.family i = I.familyOrder (I.familyOf a) (I.familyPos a) at ha
    rw [I.familyPos_spec] at ha
    have hu := hunreg i hl hh
    rw [ha] at hu
    have hk := hkeys i hl hh
    have he := congrArg (fun p : Σ f : Fin I.F, Fin (I.familySize f) => st.familyKeys p.1 p.2) hslot
    exact ⟨hu,hk.trans_eq he⟩
  constructor
  · intro a
    unfold ownerAdvanceRunClock
    split_ifs with ha
    · exact Or.inr ⟨m,cell,hcell,ha.1.symm,rfl,le_refl _⟩
    · exact hclock a
  · refine ⟨h.storage,h.structural,h.unopened,h.lower,h.keys,?_,?_,h.feasible,h.localFeasible⟩
    · intro a hreg
      unfold ownerAdvanceRunClock
      split_ifs with ha
      · exact (hfor a ha.1 ha.2.1 ha.2.2).2
      · exact h.keyClean a hreg
    · intro a s hs x hx
      unfold ownerAdvanceRunClock
      split_ifs with ha
      · have hp := hfor a ha.1 ha.2.1 ha.2.2
        exact hp.2.trans (h.lower a hp.1 s hs x)
      · exact h.clean a s hs x hx
end SSSP.Auxiliary
