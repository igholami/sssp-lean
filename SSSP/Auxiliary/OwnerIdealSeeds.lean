import SSSP.Auxiliary.OwnerCellSemantics
import SSSP.Evaluation.ProtectedAvailability
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Ghost native offers used in the protected-state proof: owner-tree bounds
and distances through the final nondefining edge before entering a local atom.
These values are not consulted by the runtime interpreter. -/
noncomputable def ownerIdealOffers (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    List (Fin (I.bundle a).cap.D.N × ℝ) :=
  (List.finRange (atomPosGraph D cert (I.rep a)).n).flatMap fun v =>
    let physical := atomVertProj D cert (I.rep a) v
    let native := (I.bundle a).cap.nativeEntry v
    (native,auxR D cert physical) ::
      ((auxGraph D cert).adj physical).filterMap fun e =>
        if e ∈ atomEdgeSet D cert then none else
          some (native,J_aux D cert (ownerExitHead D cert physical e) + (auxGraph D cert).w e)

theorem ownerIdeal_native_proj (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (v : Fin (atomPosGraph D cert (I.rep a)).n) :
    (I.bundle a).cap.D.proj ((I.bundle a).cap.nativeEntry v) = atomVertProj D cert (I.rep a) v := by
  have hp := (I.bundle a).cap.nativeEntry_localProj
    (show Fin (atomReplaceable D cert hmst (I.rep a) (I.rep_nonroot a)).graph.n from v)
  exact ((I.bundle a).cap.proj_eq _).trans (congrArg (atomVertProj D cert (I.rep a)) hp)

theorem ownerIdeal_edge_feasible (v : Fin (auxGraph D cert).n) (e : Fin (auxGraph D cert).m)
    (he : e ∈ (auxGraph D cert).adj v) :
    targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v ≤
      ((J_aux D cert (ownerExitHead D cert v e) + (auxGraph D cert).w e : ℝ) : WithTop ℝ) := by
  have hs := ownerExitHead_step D cert he
  have hedge : (auxGraph D cert).toMultigraph.dist (ownerExitHead D cert v e) v ≤
      ((auxGraph D cert).w e : WithTop ℝ) := by
    simpa [Multigraph.Walk.len] using (auxGraph D cert).toMultigraph.dist_le_walk
      (.cons e ((auxGraph D cert).toMultigraph.edgeStep_symm hs) (.nil v))
  have htri := targetDist_le_add_dist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
    (ownerExitHead D cert v e) v
  rw [ownerRoot_targetDist D cert (ownerExitHead D cert v e)] at htri
  exact htri.trans ((add_le_add (le_refl _) hedge).trans (by rw [WithTop.coe_add]))

theorem ownerIdealOffers_feasible (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    ∀ x d, (x,d) ∈ ownerIdealOffers D cert hmst I a →
      targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] ((I.bundle a).cap.D.proj x) ≤
        (d : WithTop ℝ) := by
  intro x d hm
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
  rcases List.mem_cons.mp hm with h | h
  · cases h
    rw [ownerIdeal_native_proj,ownerRoot_targetDist D cert]
    exact WithTop.coe_le_coe.mpr (J_aux_sandwich D cert hmst _).2.1
  · obtain ⟨e,he,hval⟩ := List.mem_filterMap.mp h
    split_ifs at hval with hint
    cases hval
    rw [ownerIdeal_native_proj]
    exact ownerIdeal_edge_feasible D cert _ e he

/-- Local proof instance whose protected copies are justified by genuine
native entry routes. The actual scheduler does not evaluate this instance. -/
noncomputable def ownerIdealSeeded (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    SeededOrderedHierarchy (I.bundle a).cap.D where
  toOrderedHierarchy := (I.bundle a).cap.H
  sources := [(auxRoot D cert,0)]
  initOffer := (reduceInitOffers (I.bundle a).cap.D (ownerIdealOffers D cert hmst I a)).val
  init_feasible := reduceInitOffers_feasible (I.bundle a).cap.D [(auxRoot D cert,0)]
    (ownerIdealOffers D cert hmst I a) (ownerIdealOffers_feasible D cert hmst I a)

end SSSP.Auxiliary
