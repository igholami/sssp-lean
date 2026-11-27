import SSSP.Auxiliary.OwnerIdealSeeds
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerIndex_rep_injective (I : OwnerSchedulerIndex D cert hmst) : Function.Injective I.rep := by
  intro a b h
  let lookup : Fin (auxGraph D cert).n → Option (Fin I.A) := fun v =>
    if hv : v ≠ auxRoot D cert then some (I.atomOfVertex v hv) else none
  have hh := congrArg lookup h
  simpa only [lookup,dif_pos (I.rep_nonroot a),dif_pos (I.rep_nonroot b),I.rep_atom,
    Option.some.injEq] using hh

theorem ownerIndex_localVertex_nonroot (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (v : Fin (atomPosGraph D cert (I.rep a)).n) : atomVertProj D cert (I.rep a) v ≠ auxRoot D cert :=
  ((atom_properties D cert hmst (I.rep_nonroot a)).1 _ (atomVertProj_mem D cert (I.rep a) v)).1

theorem ownerIndex_atomOf_localVertex (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (v : Fin (atomPosGraph D cert (I.rep a)).n)
    (hv : atomVertProj D cert (I.rep a) v ≠ auxRoot D cert) :
    I.atomOfVertex (atomVertProj D cert (I.rep a) v) hv = a := by
  apply ownerIndex_rep_injective D cert hmst I
  rw [I.atomOfVertex_spec,atomRep_eq_of_mem D cert (atomVertProj_mem D cert (I.rep a) v),I.rep_canonical]

/-- Runtime native lookup targets precisely the capped hierarchy's native entry
copy in the correct heterogeneous local state slot. -/
theorem ownerIndex_native_slot (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (v : Fin (atomPosGraph D cert (I.rep a)).n)
    (hv : atomVertProj D cert (I.rep a) v ≠ auxRoot D cert) :
    (⟨I.atomOfVertex (atomVertProj D cert (I.rep a) v) hv,
      I.native (atomVertProj D cert (I.rep a) v) hv⟩ : Σ a : Fin I.A, Fin (I.bundle a).cap.D.N) =
      ⟨a,(I.bundle a).cap.nativeEntry v⟩ := by
  have ha := ownerIndex_atomOf_localVertex D cert hmst I a v hv
  generalize hphysical : atomVertProj D cert (I.rep a) v = physical at hv ha ⊢
  subst a
  rw [I.native_eq]
  have hidx : atomVertIdx D cert (I.rep (I.atomOfVertex physical hv)) physical
      (by rw [I.atomOfVertex_spec]; exact mem_atomOf_atomRep D cert physical) = v := by
    apply atomVertProj_inj D cert (I.rep (I.atomOfVertex physical hv))
    exact (atomVertProj_atomVertIdx D cert _ physical _).trans hphysical.symm
  rw [hidx]

theorem ownerIndex_atomOf_localCopy (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (x : Fin (I.bundle a).cap.D.N) (hv : (I.bundle a).cap.D.proj x ≠ auxRoot D cert) :
    I.atomOfVertex ((I.bundle a).cap.D.proj x) hv = a := by
  have hproj : (I.bundle a).cap.D.proj x =
      atomVertProj D cert (I.rep a) ((I.bundle a).cap.localProj x) := (I.bundle a).cap.proj_eq x
  have hv' : atomVertProj D cert (I.rep a) ((I.bundle a).cap.localProj x) ≠ auxRoot D cert := by
    simpa only [hproj] using hv
  have h := ownerIndex_atomOf_localVertex D cert hmst I a ((I.bundle a).cap.localProj x) hv'
  simpa only [hproj] using h

end SSSP.Auxiliary
