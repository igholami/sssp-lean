import SSSP.Auxiliary.OwnerActivationCertificate
import SSSP.Auxiliary.OwnerNativeIndex
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerIndex_order_mem_family (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (i : Fin (I.familySize f)) :
    I.rep (I.familyOrder f i) ∈ familyAtoms D cert (I.familyID f).1 (I.familyID f).2 := by
  apply (mem_familyOrderedAtoms_iff D cert _ _ _).mp
  rw [← I.familyOrder_reps f]
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

theorem ownerIndex_rep_mem_family (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    I.rep a ∈ familyAtoms D cert (I.familyID (I.familyOf a)).1
      (I.familyID (I.familyOf a)).2 := by
  have h := ownerIndex_order_mem_family D cert hmst I (I.familyOf a) (I.familyPos a)
  rwa [I.familyPos_spec a] at h

theorem ownerVertex_family_geometry (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) :
    let f := I.familyOf (I.atomOfVertex v hv)
    graphPieceRep D cert v = graphPieceRep D cert (ownerFamilyAnchor D cert hmst I f) ∧
    qIdx D cert v = qIdx D cert (ownerFamilyAnchor D cert hmst I f) ∧
    qVal D cert v = I.width f := by
  let a := I.atomOfVertex v hv
  let f := I.familyOf a
  have hm : v ∈ atomOf D cert (I.rep a) := by
    rw [I.atomOfVertex_spec]
    exact mem_atomOf_atomRep D cert v
  have hp := (atom_properties D cert hmst (I.rep_nonroot a)).1 v hm
  have ha := ownerIndex_rep_mem_family D cert hmst I a
  have hb := ownerIndex_order_mem_family D cert hmst I f
    ⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (I.familySize_pos f)⟩
  have hag := family_atom_graphPieceRep D cert ha
  have hbg := family_atom_graphPieceRep D cert hb
  have haq := (Finset.mem_filter.mp ha).2.2
  have hbq := (Finset.mem_filter.mp hb).2.2
  change graphPieceRep D cert v = graphPieceRep D cert (ownerFamilyAnchor D cert hmst I f) ∧
    qIdx D cert v = qIdx D cert (ownerFamilyAnchor D cert hmst I f) ∧ qVal D cert v = I.width f
  refine ⟨hp.2.1.trans (hag.trans hbg.symm), ?_, ?_⟩
  · exact (qIdx_eq_of_mem_atom D cert hmst (I.rep_nonroot a) hm).trans (haq.trans hbq.symm)
  · exact hp.2.2.2.1.trans ((family_atom_qVal_eq D cert ha).trans (I.width_eq f).symm)

theorem ownerVertex_start_marker (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert)
    (t : ℝ) (htR : t ≤ auxR D cert v) :
    OwnerFamilyMarker D cert hmst I (I.familyOf (I.atomOfVertex v hv))
      (cellIndex D cert v t) (I.markerOf.symm (cellStartMarker D cert hv htR)) := by
  have hg := ownerVertex_family_geometry D cert hmst I v hv
  unfold OwnerFamilyMarker
  simp only [Equiv.apply_symm_apply]
  have hget : (allMarkersList D cert)[(cellStartMarker D cert hv htR).val] =
      (graphPieceRep D cert v,cellStartCoord D cert v t) := by
    unfold cellStartMarker markerIdx
    exact List.getElem_idxOf _
  rw [hget]
  exact Prod.ext hg.1 (by simp only [cellStartCoord,hg.2.1])

/-- An indexed canonical activation has the same marker as the physical
width-cell containing any timestamp in its half-open window. -/
theorem ownerCanonicalActivation_marker (I : OwnerSchedulerIndex D cert hmst)
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (hc : OwnerCanonicalActivation D cert hmst I m cell)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert)
    (hf : I.familyOf (I.atomOfVertex v hv) = cell.family)
    (t : ℝ) (hl : cell.left ≤ t) (hr : t < cell.right)
    (htR : t ≤ auxR D cert v) :
    I.markerOf m = cellStartMarker D cert hv htR := by
  obtain ⟨j,hj,hleft,hright,hh,hmark⟩ := hc
  have hg := ownerVertex_family_geometry D cert hmst I v hv
  have hq : qVal D cert v = I.width cell.family := hg.2.2.trans (congrArg I.width hf)
  have hpos := I.width_pos cell.family
  have hfloor : cellIndex D cert v t = j := by
    unfold cellIndex
    rw [hq]
    have ht0 : 0 ≤ t := le_trans (by rw [hleft]; positivity) hl
    apply (Nat.floor_eq_iff (div_nonneg ht0 (le_of_lt hpos))).mpr
    constructor
    · exact (le_div_iff₀ hpos).mpr (by simpa only [hleft] using hl)
    · apply (div_lt_iff₀ hpos).mpr
      have hr' : t < (j : ℝ) * I.width cell.family + I.width cell.family := by
        simpa only [hright,hleft] using hr
      simpa only [add_mul,one_mul] using hr'
  have hown := ownerVertex_start_marker D cert hmst I v hv t htR
  rw [hfloor,hf] at hown
  simp only [OwnerFamilyMarker,Equiv.apply_symm_apply] at hown
  have heq : (allMarkersList D cert)[(I.markerOf m).val] =
      (allMarkersList D cert)[(cellStartMarker D cert hv htR).val] := hmark.trans hown.symm
  apply Fin.ext
  exact (allMarkersList_nodup D cert).getElem_inj_iff.mp heq

end SSSP.Auxiliary
