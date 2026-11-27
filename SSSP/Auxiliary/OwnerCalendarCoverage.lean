import SSSP.Auxiliary.OwnerInitialFamilyLeases
import SSSP.Auxiliary.OwnerActivationPredecessor
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The inclusive family horizon covers every physical vertex of each atom,
using the computed atom-tree diameter rather than just representative radii. -/
theorem ownerIndex_J_le_familyHorizon (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (v : Fin (auxGraph D cert).n) (hv : v ∈ atomOf D cert (I.rep a)) :
    J_aux D cert v ≤ familyHorizon D cert (I.familyID (I.familyOf a)).1 (I.familyID (I.familyOf a)).2 := by
  have hm := ownerIndex_rep_mem_family D cert hmst I a
  have hne : (familyAtoms D cert (I.familyID (I.familyOf a)).1 (I.familyID (I.familyOf a)).2).Nonempty := ⟨_,hm⟩
  have hspan := J_aux_le_add_atomTreeWeight D cert (self_mem_atomOf D cert (I.rep a)) hv
  have hR := (J_aux_sandwich D cert hmst (I.rep a)).2.1
  have hmax : auxR D cert (I.rep a) + atomTreeWeight D cert (I.rep a) ≤
      familyHorizon D cert (I.familyID (I.familyOf a)).1 (I.familyID (I.familyOf a)).2 := by
    rw [familyHorizon,dif_pos hne]
    exact Finset.le_sup' (f := fun r => auxR D cert r + atomTreeWeight D cert r) hm
  exact hspan.trans ((add_le_add hR (le_refl (atomTreeWeight D cert (I.rep a)))).trans hmax)

/-- Every physical auxiliary target's source distance is contained in an
actual activation-array cell of its own family. Both calendar coverage and
inclusive horizon filtering are discharged from the concrete index certificate. -/
theorem ownerPhysical_activation (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) :
    ∃ m : Fin I.M, ∃ cell : OwnerFamilyActivation I.F,
      cell ∈ I.activations m ∧ cell.family = I.familyOf (I.atomOfVertex v hv) ∧
      cell.left ≤ J_aux D cert v ∧ J_aux D cert v < cell.right := by
  let a := I.atomOfVertex v hv
  let f := I.familyOf a
  let j := cellIndex D cert v (J_aux D cert v)
  have hg := ownerVertex_family_geometry D cert hmst I v hv
  have hcap := (J_aux_sandwich D cert hmst v).2.1
  have hj : j < ownerFamilyCalendarCount D cert hmst I f := by
    dsimp only [ownerFamilyCalendarCount]
    rw [← hg.1,← hg.2.1]
    exact cellIndex_lt_cellCount D cert hv hcap
  have hbounds := cellIndex_bounds D cert hv (J_aux_nonneg D cert v)
  have hleft : (j : ℝ) * I.width f ≤ J_aux D cert v := by
    simpa only [hg.2.2] using hbounds.1
  have hright : J_aux D cert v < (j : ℝ) * I.width f + I.width f := by
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,hg.2.2] using hbounds.2
  have hvm : v ∈ atomOf D cert (I.rep a) := by
    dsimp only [a]
    rw [I.atomOfVertex_spec]
    exact mem_atomOf_atomRep D cert v
  have hhor := ownerIndex_J_le_familyHorizon D cert hmst I a v hvm
  obtain ⟨m,hm⟩ := hc.activation_at D cert hmst I f j hj (hleft.trans hhor)
  exact ⟨m,_,hm,rfl,hleft,hright⟩
/-- The covering activation is stored at precisely the target's distance-cell
marker, so an earlier physical cell is an earlier actual activation event. -/
theorem ownerPhysical_activation_marker (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) :
    ∃ m : Fin I.M, ∃ cell : OwnerFamilyActivation I.F,
      cell ∈ I.activations m ∧ cell.family = I.familyOf (I.atomOfVertex v hv) ∧
      cell.left ≤ J_aux D cert v ∧ J_aux D cert v < cell.right ∧
      I.markerOf m = cellStartMarker D cert hv (J_aux_sandwich D cert hmst v).2.1 := by
  obtain ⟨m,cell,hm,hf,hl,hr⟩ := ownerPhysical_activation D cert hmst I hc v hv
  exact ⟨m,cell,hm,hf,hl,hr,ownerCanonicalActivation_marker D cert hmst I m cell
    ((hc.activation_iff m cell).mp hm) v hv hf.symm (J_aux D cert v) hl hr
      (J_aux_sandwich D cert hmst v).2.1⟩

theorem ownerNoMarkers_only_root (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (hM : I.M = 0)
    (v : Fin (auxGraph D cert).n) : v = auxRoot D cert := by
  by_contra hv
  obtain ⟨m,cell,hm,hrest⟩ := ownerPhysical_activation D cert hmst I hc v hv
  have hlt := m.isLt
  omega

end SSSP.Auxiliary
