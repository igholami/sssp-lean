import SSSP.Auxiliary.OwnerSchedulerCore
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerFamilyAnchor (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F) :
    Fin (auxGraph D cert).n :=
  I.rep (I.familyOrder f ⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (I.familySize_pos f)⟩)

noncomputable def ownerFamilyCalendarCount (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F) : ℕ :=
  cellCount D cert (graphPieceRep D cert (ownerFamilyAnchor D cert hmst I f))
    (qIdx D cert (ownerFamilyAnchor D cert hmst I f))

/-- Exact array identity for a family's width-calendar starting marker. -/
def OwnerFamilyMarker (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (j : ℕ) (m : Fin I.M) : Prop :=
  (allMarkersList D cert)[(I.markerOf m).val]'(I.markerOf m).isLt =
    (graphPieceRep D cert (ownerFamilyAnchor D cert hmst I f),
      j * 2 ^ qIdx D cert (ownerFamilyAnchor D cert hmst I f))

def OwnerCanonicalActivation (I : OwnerSchedulerIndex D cert hmst)
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F) : Prop :=
  ∃ j : ℕ, j < ownerFamilyCalendarCount D cert hmst I cell.family ∧
    cell.left = (j : ℝ) * I.width cell.family ∧
    cell.right = cell.left + I.width cell.family ∧
    cell.left ≤ familyHorizon D cert (I.familyID cell.family).1 (I.familyID cell.family).2 ∧
    OwnerFamilyMarker D cert hmst I cell.family j m

/-- Static calendar-array certificates consumed by the scheduler correctness
proof: exact prefix membership, unique family records, and calendar coverage. -/
structure OwnerActivationCertificate (I : OwnerSchedulerIndex D cert hmst) : Prop where
  activation_iff : ∀ m cell, cell ∈ I.activations m ↔ OwnerCanonicalActivation D cert hmst I m cell
  distinct_families : ∀ m, (I.activations m).Pairwise (fun c d => c.family ≠ d.family)
  marker_coverage : ∀ f j, j < ownerFamilyCalendarCount D cert hmst I f →
    ∃ m, OwnerFamilyMarker D cert hmst I f j m

theorem OwnerActivationCertificate.activation_at (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (f : Fin I.F) (j : ℕ)
    (hj : j < ownerFamilyCalendarCount D cert hmst I f)
    (hh : (j : ℝ) * I.width f ≤ familyHorizon D cert (I.familyID f).1 (I.familyID f).2) :
    ∃ m, ({
      family := f
      left := (j : ℝ) * I.width f
      right := (j : ℝ) * I.width f + I.width f} : OwnerFamilyActivation I.F) ∈ I.activations m := by
  obtain ⟨m,hm⟩ := hc.marker_coverage f j hj
  exact ⟨m,(hc.activation_iff m _).mpr ⟨j,hj,rfl,rfl,hh,hm⟩⟩

theorem OwnerActivationCertificate.window (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hm : cell ∈ I.activations m) :
    0 ≤ cell.left ∧ cell.left < cell.right := by
  obtain ⟨j,hj,hl,hr,hh,hmarker⟩ := (hc.activation_iff m cell).mp hm
  constructor
  · rw [hl]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (I.width_pos _))
  · rw [hr]
    linarith [I.width_pos cell.family]

end SSSP.Auxiliary
