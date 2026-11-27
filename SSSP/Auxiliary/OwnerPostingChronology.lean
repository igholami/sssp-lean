import SSSP.Auxiliary.OwnerMarkerOrder
import SSSP.Auxiliary.OwnerFamilyGeometry
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- A retained exit cannot decrease the pending frontier behind any previously
processed cell of its receiving family. Both marker identities are static
calendar-array identities; precedence follows from the actual marker DAG. -/
theorem ownerRetained_after_previous_cell (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    {u v : Fin (auxGraph D cert).n} {e : Fin (auxGraph D cert).m} {d : ℝ}
    (hr : interatomOfferRetained D cert u v e d)
    (current previous : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (hp : cell ∈ I.activations previous)
    (hbefore : I.markerOrder.idxOf previous ≤ I.markerOrder.idxOf current)
    (hsource : I.markerOf current = cellStartMarker D cert hr.1 hr.2.2.2.2.2.2.1)
    (hwidth : qVal D cert v = I.width cell.family)
    (hdest : OwnerFamilyMarker D cert hmst I cell.family (cellIndex D cert v (d + (auxGraph D cert).w e))
      (I.markerOf.symm (cellStartMarker D cert hr.2.1 hr.2.2.2.2.2.2.2))) :
    cell.right ≤ d + (auxGraph D cert).w e := by
  obtain ⟨j,hj,hlo,hhi,hh,hmarker⟩ := (hc.activation_iff previous cell).mp hp
  let destination := I.markerOf.symm (cellStartMarker D cert hr.2.1 hr.2.2.2.2.2.2.2)
  have hchron := (ownerMarkerOrder_retained D cert hmst I hr).1
  have hsrc := ownerMarkerOrder_idx D cert hmst I current
  rw [hsource] at hsrc
  have hdst := ownerMarkerOrder_idx D cert hmst I destination
  dsimp only [destination] at hdst
  simp only [Equiv.apply_symm_apply] at hdst
  have hcurdest : I.markerOrder.idxOf current < I.markerOrder.idxOf destination := by
    simpa only [hsrc,hdst] using hchron
  have hfront := ownerFamilyMarker_frontier D cert hmst I cell.family j
    (cellIndex D cert v (d + (auxGraph D cert).w e)) previous destination hmarker hdest
    (lt_of_le_of_lt hbefore hcurdest)
  have hpos := I.width_pos cell.family
  have hd0 : 0 ≤ d + (auxGraph D cert).w e := by
    have hz := hr.2.2.2.2.2.1
    have hw := (auxGraph D cert).w_pos e
    linarith
  have hstart : (cellIndex D cert v (d + (auxGraph D cert).w e) : ℝ) * I.width cell.family ≤
      d + (auxGraph D cert).w e := by
    unfold cellIndex
    rw [hwidth]
    exact (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hd0 (le_of_lt hpos)))
  have hcast : ((j + 1 : ℕ) : ℝ) ≤ (cellIndex D cert v (d + (auxGraph D cert).w e) : ℝ) := by
    exact_mod_cast hfront
  have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hpos)
  rw [hhi,hlo]
  have heq : (j : ℝ) * I.width cell.family + I.width cell.family =
      ((j+1 : ℕ) : ℝ) * I.width cell.family := by push_cast; ring
  exact heq ▸ hmul.trans hstart

/-- Concrete chronological nonretroactivity using only actual activation-array
membership, the emitted timestamp's source window, and the marker prefix. -/
theorem ownerRetained_nonretroactive (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    {u v : Fin (auxGraph D cert).n} {e : Fin (auxGraph D cert).m} {d : ℝ}
    (hr : interatomOfferRetained D cert u v e d)
    (current previous : Fin I.M) (source receiver : OwnerFamilyActivation I.F)
    (hsource : source ∈ I.activations current) (hreceiver : receiver ∈ I.activations previous)
    (hbefore : I.markerOrder.idxOf previous ≤ I.markerOrder.idxOf current)
    (hsfamily : I.familyOf (I.atomOfVertex u hr.1) = source.family)
    (hrfamily : I.familyOf (I.atomOfVertex v hr.2.1) = receiver.family)
    (hlo : source.left ≤ d) (hhi : d < source.right) :
    receiver.right ≤ d + (auxGraph D cert).w e := by
  have hsourceMarker := ownerCanonicalActivation_marker D cert hmst I current source
    ((hc.activation_iff current source).mp hsource) u hr.1 hsfamily d hlo hhi hr.2.2.2.2.2.2.1
  have hg := ownerVertex_family_geometry D cert hmst I v hr.2.1
  have hwidth : qVal D cert v = I.width receiver.family :=
    hg.2.2.trans (congrArg I.width hrfamily)
  have hdest := ownerVertex_start_marker D cert hmst I v hr.2.1
    (d + (auxGraph D cert).w e) hr.2.2.2.2.2.2.2
  rw [hrfamily] at hdest
  exact ownerRetained_after_previous_cell D cert hmst I hc hr current previous receiver
    hreceiver hbefore hsourceMarker hwidth hdest

end SSSP.Auxiliary
