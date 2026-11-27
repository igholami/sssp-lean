import SSSP.Auxiliary.OwnerActivationCertificate
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

private theorem idxOf_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (xs : List α) (x : α) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
    by_cases he : x = y
    · subst x
      simp
    · have hfe : f x ≠ f y := fun h => he (hf h)
      simp [List.idxOf_cons,Ne.symm he,Ne.symm hfe,ih]

def ownerMarkerOrder (I : OwnerSchedulerIndex D cert hmst) : List (Fin (markerDAG D cert).k) :=
  I.markerOrder.map I.markerOf

theorem ownerMarkerOrder_idx (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M) :
    (ownerMarkerOrder D cert hmst I).idxOf (I.markerOf m) = I.markerOrder.idxOf m :=
  idxOf_map_injective I.markerOf I.markerOf.injective I.markerOrder m

theorem ownerMarkerOrder_topo (I : OwnerSchedulerIndex D cert hmst) :
    ∀ u v : Fin (markerDAG D cert).k, v ∈ (markerDAG D cert).adj u →
      (ownerMarkerOrder D cert hmst I).idxOf u < (ownerMarkerOrder D cert hmst I).idxOf v := by
  intro u v huv
  have h := I.markerOrder_topo (I.markerOf.symm u) (I.markerOf.symm v)
    (by simpa only [Equiv.apply_symm_apply] using huv)
  have hu := ownerMarkerOrder_idx D cert hmst I (I.markerOf.symm u)
  have hv := ownerMarkerOrder_idx D cert hmst I (I.markerOf.symm v)
  simp only [Equiv.apply_symm_apply] at hu hv
  rw [hu,hv]
  exact h

/-- Every retained actual batched exit is directed to a strictly later marker
in the scheduler's supplied, certified topological permutation. -/
theorem ownerMarkerOrder_retained (I : OwnerSchedulerIndex D cert hmst)
    {u v : Fin (auxGraph D cert).n} {e : Fin (auxGraph D cert).m} {d : ℝ}
    (hr : interatomOfferRetained D cert u v e d) :
    (ownerMarkerOrder D cert hmst I).idxOf (cellStartMarker D cert hr.1 hr.2.2.2.2.2.2.1) <
      (ownerMarkerOrder D cert hmst I).idxOf (cellStartMarker D cert hr.2.1 hr.2.2.2.2.2.2.2) ∧
    (ownerMarkerOrder D cert hmst I).idxOf (cellEndMarker D cert hr.1 hr.2.2.2.2.2.2.1) <
      (ownerMarkerOrder D cert hmst I).idxOf (cellStartMarker D cert hr.2.1 hr.2.2.2.2.2.2.2) :=
  chronology_retained_precedes D cert hmst (ownerMarkerOrder_topo D cert hmst I) hr

private theorem marker_eq_of_raw (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (c : Fin (auxGraph D cert).n) (j : ℕ)
    (h : (allMarkersList D cert)[(I.markerOf m).val]'(I.markerOf m).isLt = (c,j)) :
    ∃ hm : c ∈ graphPieceReps D cert ∧ j ∈ pieceMarkerCoords D cert c,
      I.markerOf m = markerIdx D cert c j hm := by
  have hmem : (c,j) ∈ allMarkersList D cert := h ▸ List.getElem_mem (I.markerOf m).isLt
  have hm := (mem_allMarkersList_iff D cert c j).mp hmem
  refine ⟨hm,?_⟩
  apply Fin.ext
  have hi := List.Nodup.idxOf_getElem (allMarkersList_nodup D cert) (I.markerOf m).val (I.markerOf m).isLt
  rw [h] at hi
  exact hi.symm

/-- Family-cell coordinate order agrees with the actual marker permutation. -/
theorem ownerFamilyMarker_order (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (j k : ℕ) (m n : Fin I.M)
    (hm : OwnerFamilyMarker D cert hmst I f j m)
    (hn : OwnerFamilyMarker D cert hmst I f k n) (hjk : j < k) :
    I.markerOrder.idxOf m < I.markerOrder.idxOf n := by
  obtain ⟨hp,heqm⟩ := marker_eq_of_raw D cert hmst I m _ _ hm
  obtain ⟨hq,heqn⟩ := marker_eq_of_raw D cert hmst I n _ _ hn
  have hcoord : j * 2 ^ qIdx D cert (ownerFamilyAnchor D cert hmst I f) <
      k * 2 ^ qIdx D cert (ownerFamilyAnchor D cert hmst I f) :=
    Nat.mul_lt_mul_of_pos_right hjk (pow_pos (by decide) _)
  have h := markerDAG_chain_topo_lt D cert (ownerMarkerOrder_topo D cert hmst I)
    hp.1 hp.2 hq.2 hcoord
  rw [← heqm,← heqn] at h
  calc
    I.markerOrder.idxOf m = (ownerMarkerOrder D cert hmst I).idxOf (I.markerOf m) :=
      (ownerMarkerOrder_idx D cert hmst I m).symm
    _ < (ownerMarkerOrder D cert hmst I).idxOf (I.markerOf n) := h
    _ = I.markerOrder.idxOf n := ownerMarkerOrder_idx D cert hmst I n

/-- Earlier visited receiving-family cells end before the start of a later
receiving cell. This is the static frontier fact used for batched outside offers. -/
theorem ownerFamilyMarker_frontier (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (j k : ℕ) (m n : Fin I.M)
    (hm : OwnerFamilyMarker D cert hmst I f j m)
    (hn : OwnerFamilyMarker D cert hmst I f k n)
    (hbefore : I.markerOrder.idxOf m < I.markerOrder.idxOf n) :
    (j + 1 : ℕ) ≤ k := by
  by_contra hnot
  have hle : k ≤ j := by omega
  by_cases hjk : j = k
  · subst k
    have hraw : (allMarkersList D cert)[(I.markerOf m).val]'(I.markerOf m).isLt =
        (allMarkersList D cert)[(I.markerOf n).val]'(I.markerOf n).isLt := hm.trans hn.symm
    have hi := (List.Nodup.getElem_inj_iff (allMarkersList_nodup D cert)).mp hraw
    have heq : m = n := I.markerOf.injective (Fin.ext hi)
    subst n
    exact (lt_irrefl _ hbefore)
  · have hlt : k < j := by omega
    have hreverse := ownerFamilyMarker_order D cert hmst I f k j n m hn hm hlt
    omega

end SSSP.Auxiliary
