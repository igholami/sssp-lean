import SSSP.Auxiliary.OwnerIdealSeeds
import SSSP.Evaluation.OfferMinimum
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Every tight local witness starts at a concrete ideal native offer and that
offer equals the physical source distance at its entry vertex. -/
theorem ownerIdeal_witness_start (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    {y : Fin (I.bundle a).cap.D.N}
    (w : (ownerIdealSeeded D cert hmst I a).TightWitness y) :
    (w.start,w.startVal) ∈ ownerIdealOffers D cert hmst I a ∧
      (w.startVal : WithTop ℝ) = targetDist (auxGraph D cert).toMultigraph
        [(auxRoot D cert,0)] ((I.bundle a).cap.D.proj w.start) := by
  refine ⟨reduceInitOffers_attained _ _ w.start w.startVal w.init_eq, ?_⟩
  have h := (ownerIdealSeeded D cert hmst I a).prefix_tight w.init_eq
    (.nil w.start) w.walk w.tight
  simpa only [ownerIdealSeeded,StateGraph.Walk.len,add_zero] using h

/-- Native ideal offers are either preinstalled owner-tree bounds or a genuine
nondefining auxiliary edge entering the atom. -/
theorem ownerIdeal_offer_cases (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (x : Fin (I.bundle a).cap.D.N) (d : ℝ)
    (hm : (x,d) ∈ ownerIdealOffers D cert hmst I a) :
    ∃ v : Fin (atomPosGraph D cert (I.rep a)).n,
      x = (I.bundle a).cap.nativeEntry v ∧
      (d = auxR D cert (atomVertProj D cert (I.rep a) v) ∨
        ∃ e, e ∈ (auxGraph D cert).adj (atomVertProj D cert (I.rep a) v) ∧
          e ∉ atomEdgeSet D cert ∧
          d = J_aux D cert (ownerExitHead D cert (atomVertProj D cert (I.rep a) v) e) +
            (auxGraph D cert).w e) := by
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
  rcases List.mem_cons.mp hm with h | h
  · cases h
    exact ⟨v,rfl,Or.inl rfl⟩
  · obtain ⟨e,he,hval⟩ := List.mem_filterMap.mp h
    split_ifs at hval with hint
    cases hval
    exact ⟨v,rfl,Or.inr ⟨e,he,hint,rfl⟩⟩

/-- Geodesic realization in the capped atom supplies a protected copy of the
physical destination whenever its native entry offer is tight. -/
theorem ownerIdeal_geodesic_protected (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (s t : Fin (atomPosGraph D cert (I.rep a)).n)
    (p : (atomPosGraph D cert (I.rep a)).toMultigraph.Walk s t)
    (hgeo : ∀ q : (atomPosGraph D cert (I.rep a)).toMultigraph.Walk s t, p.len ≤ q.len)
    (hentry : ((I.bundle a).cap.nativeEntry s, J_aux D cert (atomVertProj D cert (I.rep a) s)) ∈
      ownerIdealOffers D cert hmst I a)
    (htight : J_aux D cert (atomVertProj D cert (I.rep a) s) + p.len =
      J_aux D cert (atomVertProj D cert (I.rep a) t)) :
    ∃ x : Fin (I.bundle a).cap.D.N,
      (I.bundle a).cap.D.proj x = atomVertProj D cert (I.rep a) t ∧
      (ownerIdealSeeded D cert hmst I a).Protected x := by
  obtain ⟨x,hx,q,hq⟩ := (I.bundle a).cap.geodesic_realized s t p hgeo
  have hproj : (I.bundle a).cap.D.proj x = atomVertProj D cert (I.rep a) t := by
    exact ((I.bundle a).cap.proj_eq x).trans (congrArg (atomVertProj D cert (I.rep a)) hx)
  let H := ownerIdealSeeded D cert hmst I a
  have hupper := (reduceInitOffers_spec (I.bundle a).cap.D (ownerIdealOffers D cert hmst I a)).1 _ _ hentry
  have hlower := H.init_feasible ((I.bundle a).cap.nativeEntry s)
  have hinit : H.initOffer ((I.bundle a).cap.nativeEntry s) =
      (J_aux D cert (atomVertProj D cert (I.rep a) s) : WithTop ℝ) := by
    apply le_antisymm hupper
    simpa only [H,ownerIdealSeeded,ownerIdeal_native_proj,ownerRoot_targetDist D cert] using hlower
  refine ⟨x,hproj,⟨{
    start := (I.bundle a).cap.nativeEntry s
    walk := q
    startVal := J_aux D cert (atomVertProj D cert (I.rep a) s)
    init_eq := hinit
    tight := ?_ }⟩⟩
  change ((J_aux D cert (atomVertProj D cert (I.rep a) s) + q.len : ℝ) : WithTop ℝ) =
    targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] ((I.bundle a).cap.D.proj x)
  have hlen : J_aux D cert (atomVertProj D cert (I.rep a) s) + q.len =
      J_aux D cert (atomVertProj D cert (I.rep a) t) :=
    (congrArg (fun z : ℝ => J_aux D cert (atomVertProj D cert (I.rep a) s) + z) hq).trans htight
  calc
    _ = (J_aux D cert (atomVertProj D cert (I.rep a) t) : WithTop ℝ) :=
      congrArg (fun z : ℝ => (z : WithTop ℝ)) hlen
    _ = _ := by rw [hproj,ownerRoot_targetDist D cert]

end SSSP.Auxiliary
