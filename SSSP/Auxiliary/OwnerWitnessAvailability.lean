import SSSP.Auxiliary.OwnerIdealAvailability
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerFamilyMarker_rank_le (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (j k : ℕ) (m n : Fin I.M)
    (hm : OwnerFamilyMarker D cert hmst I f j m)
    (hn : OwnerFamilyMarker D cert hmst I f k n) (hjk : j ≤ k) :
    I.markerOrder.idxOf m ≤ I.markerOrder.idxOf n := by
  rcases lt_or_eq_of_le hjk with hjk | hjk
  · exact (ownerFamilyMarker_order D cert hmst I f j k m n hm hn hjk).le
  · subst k
    have hraw := hm.trans hn.symm
    have hi := (List.Nodup.getElem_inj_iff (allMarkersList_nodup D cert)).mp hraw
    have heq := I.markerOf.injective (Fin.ext hi)
    subst n
    rfl

/-- Any entry timestamp below this activation's right endpoint belongs to
this family's current or an earlier calendar cell. -/
theorem ownerEntry_before_activation (I : OwnerSchedulerIndex D cert hmst)
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (hc : OwnerCanonicalActivation D cert hmst I m cell)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert)
    (hf : I.familyOf (I.atomOfVertex v hv) = cell.family)
    (d : ℝ) (hd : 0 ≤ d) (hcap : d ≤ auxR D cert v) (hr : d < cell.right) :
    (ownerMarkerOrder D cert hmst I).idxOf (cellStartMarker D cert hv hcap) ≤
      I.markerOrder.idxOf m := by
  obtain ⟨j,hj,hl,hh,hhorizon,hmarker⟩ := hc
  have hg := ownerVertex_family_geometry D cert hmst I v hv
  have hq : qVal D cert v = I.width cell.family := hg.2.2.trans (congrArg I.width hf)
  have hpos := I.width_pos cell.family
  have hidx : cellIndex D cert v d ≤ j := by
    unfold cellIndex
    rw [hq]
    have hdiv : d / I.width cell.family < ((j + 1 : ℕ) : ℝ) := by
      apply (div_lt_iff₀ hpos).mpr
      rw [hh,hl] at hr
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hr
    have hflo := (Nat.floor_lt (div_nonneg hd hpos.le)).mpr hdiv
    omega
  have he := ownerVertex_start_marker D cert hmst I v hv d hcap
  rw [hf] at he
  have hle := ownerFamilyMarker_rank_le D cert hmst I cell.family (cellIndex D cert v d)
    j (I.markerOf.symm (cellStartMarker D cert hv hcap)) m he hmarker hidx
  have hmap := ownerMarkerOrder_idx D cert hmst I (I.markerOf.symm (cellStartMarker D cert hv hcap))
  simpa only [Equiv.apply_symm_apply] using hmap.le.trans hle

/-- A delivered physical native offer reaches the actual capped native slot. -/
theorem ownerOfferPosted_native_local (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (a : Fin I.A)
    (v : Fin (atomPosGraph D cert (I.rep a)).n) (d : ℝ)
    (hp : OwnerOfferPosted D cert hmst I st (atomVertProj D cert (I.rep a) v) d)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s) :
    s.emitted ((I.bundle a).cap.nativeEntry v) ≠ ⊤ ∨
      s.tent ((I.bundle a).cap.nativeEntry v) ≤ (d : WithTop ℝ) := by
  let physical := atomVertProj D cert (I.rep a) v
  have hv := ownerIndex_localVertex_nonroot D cert hmst I a v
  let P : (Σ a : Fin I.A, Fin (I.bundle a).cap.D.N) → Prop := fun slot =>
    ∃ loc, st.localState slot.1 = some loc ∧
      (loc.emitted slot.2 ≠ ⊤ ∨ loc.tent slot.2 ≤ (d : WithTop ℝ))
  have hh : P ⟨I.atomOfVertex physical hv,I.native physical hv⟩ := hp hv
  rw [ownerIndex_native_slot D cert hmst I a v hv] at hh
  obtain ⟨other,ho,hh⟩ := hh
  have heq : other = s := Option.some.inj (ho.symm.trans hs)
  subst other
  exact hh

/-- Every protected witness whose target is due in the current activation
has its tight native starting offer already delivered. -/
theorem ownerIdeal_witness_posted (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hc : OwnerCanonicalActivation D cert hmst I m cell)
    (hbefore : OwnerExactBeforeMarker D cert hmst I st m)
    (hexit : OwnerExternalRelaxed D cert hmst I st)
    (hR : ∀ v, OwnerOfferPosted D cert hmst I st v (auxR D cert v))
    (hroot : ∀ e ∈ (auxGraph D cert).adj (auxRoot D cert),
      OwnerOfferPosted D cert hmst I st (ownerExitHead D cert (auxRoot D cert) e)
        ((auxGraph D cert).w e))
    (a : Fin I.A) (ha : I.familyOf a = cell.family)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    {y : Fin (I.bundle a).cap.D.N} (w : (ownerIdealSeeded D cert hmst I a).TightWitness y)
    (hy : J_aux D cert ((I.bundle a).cap.D.proj y) < cell.right) :
    s.emitted w.start ≠ ⊤ ∨ s.tent w.start ≤ (w.startVal : WithTop ℝ) := by
  obtain ⟨hoffer,hstart⟩ := ownerIdeal_witness_start D cert hmst I a w
  have hvalue : w.startVal = J_aux D cert ((I.bundle a).cap.D.proj w.start) := by
    rw [ownerRoot_targetDist D cert] at hstart
    exact WithTop.coe_injective hstart
  have htotal : w.startVal + w.walk.len = J_aux D cert ((I.bundle a).cap.D.proj y) := by
    have h := w.tight
    change ((w.startVal + w.walk.len : ℝ) : WithTop ℝ) =
      targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] ((I.bundle a).cap.D.proj y) at h
    rw [ownerRoot_targetDist D cert] at h
    exact WithTop.coe_injective h
  have hdue : w.startVal < cell.right := by linarith [w.walk.len_nonneg]
  have hp := ownerIdeal_offer_posted D cert hmst I st m hbefore hexit hR hroot a w.start
    w.startVal hoffer hvalue (by
      intro hv
      have hf := congrArg I.familyOf (ownerIndex_atomOf_localCopy D cert hmst I a w.start hv)
      exact ownerEntry_before_activation D cert hmst I m cell hc _ hv (hf.trans ha)
        _ (J_aux_nonneg D cert _) (J_aux_sandwich D cert hmst _).2.1
        (by simpa only [← hvalue] using hdue))
  obtain ⟨v,hv,_⟩ := ownerIdeal_offer_cases D cert hmst I a w.start w.startVal hoffer
  rw [hv,ownerIdeal_native_proj] at hp
  rw [hv]
  exact ownerOfferPosted_native_local D cert hmst I st a v w.startVal hp s hs
end SSSP.Auxiliary
