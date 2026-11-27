import SSSP.Auxiliary.OwnerWitnessAvailability
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- No activation of the same family occurs strictly between consecutive
width-calendar markers, even though other families may intervene. -/
theorem ownerFamilyMarker_no_between (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (f : Fin I.F) (j : ℕ)
    (previous current : Fin I.M)
    (hp : OwnerFamilyMarker D cert hmst I f j previous)
    (hn : OwnerFamilyMarker D cert hmst I f (j+1) current)
    (middle : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (hm : cell ∈ I.activations middle) (hf : cell.family = f) :
    ¬ (I.markerOrder.idxOf previous < I.markerOrder.idxOf middle ∧
      I.markerOrder.idxOf middle < I.markerOrder.idxOf current) := by
  intro hbetween
  obtain ⟨k,hk,hl,hr,hh,hraw⟩ := (hc.activation_iff middle cell).mp hm
  rw [hf] at hraw
  have hpk := ownerFamilyMarker_frontier D cert hmst I f j k previous middle hp hraw hbetween.1
  have hkn := ownerFamilyMarker_frontier D cert hmst I f k (j+1) middle current hraw hn hbetween.2
  omega

/-- The zero cell of a family has no earlier activation of that family. -/
theorem ownerFamilyMarker_zero_first (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (f : Fin I.F) (current : Fin I.M)
    (hn : OwnerFamilyMarker D cert hmst I f 0 current)
    (previous : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (hp : cell ∈ I.activations previous) (hf : cell.family = f) :
    ¬ I.markerOrder.idxOf previous < I.markerOrder.idxOf current := by
  intro hbefore
  obtain ⟨k,hk,hl,hr,hh,hraw⟩ := (hc.activation_iff previous cell).mp hp
  rw [hf] at hraw
  have h := ownerFamilyMarker_frontier D cert hmst I f k 0 previous current hraw hn hbefore
  omega

/-- Every positive activated width-cell has its preceding cell in the actual
activation arrays, at a strictly earlier marker and with no intervening cell
of this family. The inclusive horizon admits the preceding start as well. -/
theorem ownerActivation_predecessor (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (f : Fin I.F) (j : ℕ)
    (current : Fin I.M) (hj : 0 < j)
    (hcount : j < ownerFamilyCalendarCount D cert hmst I f)
    (hhorizon : (j : ℝ) * I.width f ≤ familyHorizon D cert (I.familyID f).1 (I.familyID f).2)
    (hmarker : OwnerFamilyMarker D cert hmst I f j current) :
    ∃ previous : Fin I.M,
      ({family := f,left := ((j-1 : ℕ) : ℝ) * I.width f,
        right := ((j-1 : ℕ) : ℝ) * I.width f + I.width f} : OwnerFamilyActivation I.F) ∈
        I.activations previous ∧
      I.markerOrder.idxOf previous < I.markerOrder.idxOf current ∧
      ∀ middle cell, cell ∈ I.activations middle → cell.family = f →
        ¬ (I.markerOrder.idxOf previous < I.markerOrder.idxOf middle ∧
          I.markerOrder.idxOf middle < I.markerOrder.idxOf current) := by
  have hcount' : j-1 < ownerFamilyCalendarCount D cert hmst I f := by omega
  have hjcast : ((j-1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
  have hhorizon' : (((j-1 : ℕ) : ℝ) * I.width f) ≤
      familyHorizon D cert (I.familyID f).1 (I.familyID f).2 :=
    (mul_le_mul_of_nonneg_right hjcast (I.width_pos f).le).trans hhorizon
  obtain ⟨previous,hprev⟩ := hc.activation_at D cert hmst I f (j-1) hcount' hhorizon'
  have hraw : OwnerFamilyMarker D cert hmst I f (j-1) previous := by
    obtain ⟨k,hk,hl,hr,hh,hraw⟩ := (hc.activation_iff previous _).mp hprev
    have hleft : (((j-1 : ℕ) : ℝ) * I.width f) = (k : ℝ) * I.width f := hl
    have heqreal : (((j-1 : ℕ) : ℝ)) = (k : ℝ) := (mul_left_inj' (ne_of_gt (I.width_pos f))).mp hleft
    have heq : j-1 = k := by exact_mod_cast heqreal
    rwa [← heq] at hraw
  refine ⟨previous,hprev,ownerFamilyMarker_order D cert hmst I f (j-1) j previous current hraw hmarker (by omega),?_⟩
  intro middle cell hm hf
  have hs : (j-1)+1 = j := by omega
  apply ownerFamilyMarker_no_between D cert hmst I hc f (j-1) previous current hraw
    (by simpa only [hs] using hmarker) middle cell hm hf
end SSSP.Auxiliary
