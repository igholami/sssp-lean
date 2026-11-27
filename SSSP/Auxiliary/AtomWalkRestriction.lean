import SSSP.Auxiliary.AtomLocalSetup
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

theorem atom_step_closed (r : Fin (auxGraph D cert).n)
    {x y : Fin (auxGraph D cert).n} {e : Fin (auxGraph D cert).m}
    (hx : x ∈ atomOf D cert r) (he : e ∈ atomEdgeSet D cert)
    (hs : (auxGraph D cert).toMultigraph.EdgeStep x y e) : y ∈ atomOf D cert r := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    reachableIn_trans (Finset.mem_filter.mp hx).2 (reachableIn_of_edge he hs)⟩

theorem atom_edge_lift (r : Fin (auxGraph D cert).n)
    {x y : Fin (auxGraph D cert).n} (hx : x ∈ atomOf D cert r)
    (hy : y ∈ atomOf D cert r) (e : Fin (auxGraph D cert).m)
    (he : e ∈ atomEdgeSet D cert)
    (hs : (auxGraph D cert).toMultigraph.EdgeStep x y e) :
    ∃ j : Fin (atomPosGraph D cert r).m,
      (atomPosGraph D cert r).toMultigraph.EdgeStep
        (atomVertIdx D cert r x hx) (atomVertIdx D cert r y hy) j ∧
      (atomPosGraph D cert r).w j = (auxGraph D cert).w e := by
  classical
  have hu : (auxGraph D cert).u e ∈ atomOf D cert r := by
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rwa [h1]
    · rwa [h1]
  have hv : (auxGraph D cert).v e ∈ atomOf D cert r := by
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rwa [h2]
    · rwa [h2]
  have hem : e ∈ atomEdgeListOf D cert r :=
    (mem_atomEdgeListOf_iff D cert r e).mpr ⟨he,hu,hv⟩
  let j : Fin (atomPosGraph D cert r).m :=
    ⟨(atomEdgeListOf D cert r).idxOf e,List.idxOf_lt_length_iff.mpr hem⟩
  have hget : (atomEdgeListOf D cert r)[j.val] = e := List.getElem_idxOf _
  refine ⟨j,?_,?_⟩
  · rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left
      constructor <;> apply Fin.ext <;>
        simp only [atomPosGraph,atomSubgraph,atomVertIdx,hget,h1,h2]
    · right
      constructor <;> apply Fin.ext <;>
        simp only [atomPosGraph,atomSubgraph,atomVertIdx,hget,h1,h2]
  · change (auxGraph D cert).w ((atomEdgeListOf D cert r)[j.val]) = _
    rw [hget]

/-- A defining-edge suffix of a global walk is a genuine walk in the
induced atom graph, with exactly the same length. -/
theorem atom_walk_restrict (r : Fin (auxGraph D cert).n)
    {x y : Fin (auxGraph D cert).n} (p : (auxGraph D cert).toMultigraph.Walk x y)
    (hx : x ∈ atomOf D cert r)
    (he : ∀ e ∈ p.edgeList, e ∈ atomEdgeSet D cert) :
    ∃ hy : y ∈ atomOf D cert r,
      ∃ q : (atomPosGraph D cert r).toMultigraph.Walk
        (atomVertIdx D cert r x hx) (atomVertIdx D cert r y hy), q.len = p.len := by
  classical
  induction p with
  | nil x => exact ⟨hx,.nil _,rfl⟩
  | @cons x y z e hs rest ih =>
    have hei : e ∈ atomEdgeSet D cert := he e (List.mem_cons_self ..)
    have hy := atom_step_closed D cert r hx hei hs
    obtain ⟨hz,q,hq⟩ := ih hy (fun i hi => he i (List.mem_cons_of_mem _ hi))
    obtain ⟨j,hj,hw⟩ := atom_edge_lift D cert r hx hy e hei hs
    exact ⟨hz,.cons j hj q,by simp only [Multigraph.Walk.len,hw,hq]⟩

/-- Every local defining-edge walk projects back to an auxiliary walk without
changing length. -/
theorem atom_walk_project (r : Fin (auxGraph D cert).n)
    {x y : Fin (atomPosGraph D cert r).n}
    (q : (atomPosGraph D cert r).toMultigraph.Walk x y) :
    ∃ p : (auxGraph D cert).toMultigraph.Walk
      (atomVertProj D cert r x) (atomVertProj D cert r y), p.len = q.len := by
  induction q with
  | nil x => exact ⟨.nil _,rfl⟩
  | @cons x y z e hs rest ih =>
    obtain ⟨p,hp⟩ := ih
    let i := (atomEdgeListOf D cert r)[e.val]'e.isLt
    have hu : atomVertProj D cert r ((atomPosGraph D cert r).u e) = (auxGraph D cert).u i := by
      unfold atomVertProj
      exact List.getElem_idxOf _
    have hv : atomVertProj D cert r ((atomPosGraph D cert r).v e) = (auxGraph D cert).v i := by
      unfold atomVertProj
      exact List.getElem_idxOf _
    have hstep : (auxGraph D cert).toMultigraph.EdgeStep
        (atomVertProj D cert r x) (atomVertProj D cert r y) i := by
      rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨hu.symm.trans (congrArg (atomVertProj D cert r) h1),
          hv.symm.trans (congrArg (atomVertProj D cert r) h2)⟩
      · exact Or.inr ⟨hu.symm.trans (congrArg (atomVertProj D cert r) h1),
          hv.symm.trans (congrArg (atomVertProj D cert r) h2)⟩
    refine ⟨.cons i hstep p,?_⟩
    change (auxGraph D cert).w i + p.len = (auxGraph D cert).w i + rest.len
    rw [hp]

private theorem walk_transport_length {graph : Multigraph}
    {x y x' y' : Fin graph.n} (hx : x = x') (hy : y = y')
    (p : graph.Walk x y) : ∃ q : graph.Walk x' y', q.len = p.len := by
  subst x'; subst y'; exact ⟨p,rfl⟩

/-- Global shortest defining-edge segments restrict to shortest local walks. -/
theorem atom_geodesic_restrict (r : Fin (auxGraph D cert).n)
    {x y : Fin (auxGraph D cert).n} (p : (auxGraph D cert).toMultigraph.Walk x y)
    (hx : x ∈ atomOf D cert r)
    (he : ∀ e ∈ p.edgeList, e ∈ atomEdgeSet D cert)
    (hmin : ∀ p' : (auxGraph D cert).toMultigraph.Walk x y, p.len ≤ p'.len) :
    ∃ hy : y ∈ atomOf D cert r,
      ∃ q : (atomPosGraph D cert r).toMultigraph.Walk
        (atomVertIdx D cert r x hx) (atomVertIdx D cert r y hy),
      q.len = p.len ∧ ∀ q' : (atomPosGraph D cert r).toMultigraph.Walk
        (atomVertIdx D cert r x hx) (atomVertIdx D cert r y hy), q.len ≤ q'.len := by
  obtain ⟨hy,q,hq⟩ := atom_walk_restrict D cert r p hx he
  refine ⟨hy,q,hq,?_⟩
  intro q'
  obtain ⟨projected,hprojected⟩ := atom_walk_project D cert r q'
  obtain ⟨p',htransport⟩ := walk_transport_length
    (atomVertProj_atomVertIdx D cert r x hx) (atomVertProj_atomVertIdx D cert r y hy) projected
  have hp' : p'.len = q'.len := htransport.trans hprojected
  rw [hq,← hp']
  exact hmin p'

end SSSP.Auxiliary
