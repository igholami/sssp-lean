import SSSP.Auxiliary.OwnerIdealWitness
import SSSP.Auxiliary.AtomWalkRestriction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Peel a walk toward the auxiliary root at its first nondefining edge. -/
theorem atom_walk_first_exit (r : Fin (auxGraph D cert).n)
    (hroot : auxRoot D cert ∉ atomOf D cert r)
    {x : Fin (auxGraph D cert).n}
    (p : (auxGraph D cert).toMultigraph.Walk x (auxRoot D cert))
    (hx : x ∈ atomOf D cert r) :
    ∃ s u : Fin (auxGraph D cert).n, ∃ e : Fin (auxGraph D cert).m,
      ∃ inner : (auxGraph D cert).toMultigraph.Walk x s,
      ∃ tail : (auxGraph D cert).toMultigraph.Walk u (auxRoot D cert),
      s ∈ atomOf D cert r ∧
      (auxGraph D cert).toMultigraph.EdgeStep s u e ∧ e ∉ atomEdgeSet D cert ∧
      (∀ i ∈ inner.edgeList, i ∈ atomEdgeSet D cert) ∧
      p.len = inner.len + (auxGraph D cert).w e + tail.len := by
  classical
  generalize ht : auxRoot D cert = target at p
  induction p with
  | nil x => exact False.elim (hroot (ht.symm ▸ hx))
  | @cons x y z e hs rest ih =>
    subst z
    by_cases he : e ∈ atomEdgeSet D cert
    · have hy := atom_step_closed D cert r hx he hs
      obtain ⟨s,u,f,inner,tail,hsm,hstep,hf,hi,hlen⟩ := ih hy rfl
      refine ⟨s,u,f,.cons e hs inner,tail,hsm,hstep,hf,?_,?_⟩
      · intro i hm
        rcases List.mem_cons.mp hm with h | h
        · simpa only [h] using he
        · exact hi i h
      · simp only [Multigraph.Walk.len]
        linarith
    · exact ⟨x,y,e,.nil x,rest,hx,hs,he,by simp [Multigraph.Walk.edgeList],by
        simp only [Multigraph.Walk.len]; ring⟩

private theorem owner_J_triangle_walk {x y : Fin (auxGraph D cert).n}
    (p : (auxGraph D cert).toMultigraph.Walk x y) :
    J_aux D cert x ≤ p.len + J_aux D cert y := by
  obtain ⟨q,hq⟩ := J_aux_exists_geodesic D cert y
  have h := J_aux_le_walk D cert (p.append q)
  calc
    _ ≤ (p.append q).len := h
    _ = p.len + q.len := p.len_append q
    _ = _ := by rw [hq]

private theorem tight_segment_arithmetic (dx ds du length weight remaining : ℝ)
    (heq : dx = length + weight + remaining) (ht : du ≤ remaining)
    (he : ds ≤ weight + du) (hx : dx ≤ length + ds) :
    ds + length = dx ∧ ds = du + weight := by
  constructor <;> linarith

/-- Every physical vertex has a protected local copy, justified by the first
nondefining edge of an actual global geodesic toward the source. -/
theorem ownerIdeal_physical_coverage (hmst : T.IsMST) (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) :
    let a := I.atomOfVertex v hv
    ∃ x : Fin (I.bundle a).cap.D.N,
      (I.bundle a).cap.D.proj x = v ∧ (ownerIdealSeeded D cert hmst I a).Protected x := by
  classical
  let a := I.atomOfVertex v hv
  let r := I.rep a
  have hvm : v ∈ atomOf D cert r := by
    dsimp only [r,a]
    rw [I.atomOfVertex_spec]
    exact mem_atomOf_atomRep D cert v
  have hroot : auxRoot D cert ∉ atomOf D cert r := by
    intro h
    exact ((atom_properties D cert hmst (I.rep_nonroot a)).1 _ h).1 rfl
  obtain ⟨p,hp⟩ := J_aux_exists_geodesic D cert v
  obtain ⟨s,u,e,inner,tail,hsm,hs,he,hi,hlen⟩ := atom_walk_first_exit D cert r hroot p hvm
  have ht := J_aux_le_walk D cert tail
  have hentryle := owner_J_triangle_walk D cert
    ((.cons e hs (.nil u)) : (auxGraph D cert).toMultigraph.Walk s u)
  simp only [Multigraph.Walk.len,add_zero] at hentryle
  have hvle := owner_J_triangle_walk D cert inner
  have heq : J_aux D cert v = inner.len + (auxGraph D cert).w e + tail.len := hp.symm.trans hlen
  obtain ⟨htight,henter⟩ := tight_segment_arithmetic
    (J_aux D cert v) (J_aux D cert s) (J_aux D cert u)
    inner.len ((auxGraph D cert).w e) tail.len heq ht hentryle hvle
  have hminimal : ∀ q : (auxGraph D cert).toMultigraph.Walk v s, inner.len ≤ q.len := by
    intro q
    have hq := J_aux_le_walk D cert (q.append (.cons e hs tail))
    have hlq : (q.append (.cons e hs tail)).len = q.len + (auxGraph D cert).w e + tail.len := by
      rw [Multigraph.Walk.len_append,Multigraph.Walk.len]
      ring
    have hbound := hq.trans_eq hlq
    linarith only [hbound,heq]
  have hirev : ∀ i ∈ inner.reverse.edgeList, i ∈ atomEdgeSet D cert := by
    intro i hm
    have huse : WalkUsesOnly (atomEdgeSet D cert) inner :=
      (walkUsesOnly_iff_mem_edgeList _ inner).mpr hi
    exact (walkUsesOnly_iff_mem_edgeList _ inner.reverse).mp
      ((walkUsesOnly_reverse inner).mpr huse) i hm
  have hminrev : ∀ q : (auxGraph D cert).toMultigraph.Walk s v, inner.reverse.len ≤ q.len := by
    intro q
    simpa only [Multigraph.Walk.len_reverse] using hminimal q.reverse
  obtain ⟨hvend,q,hq,hqmin⟩ := atom_geodesic_restrict D cert r inner.reverse hsm hirev hminrev
  have he_adj : e ∈ (auxGraph D cert).adj s := by
    apply ((auxGraph D cert).adj_mem s e).mpr
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hhead : ownerExitHead D cert s e = u := by
    unfold ownerExitHead
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp [h1,h2]
    · by_cases hsu : s = u
      · simp [h1,h2,hsu]
      · simp [h1,h2,Ne.symm hsu]
  let si := atomVertIdx D cert r s hsm
  let vi := atomVertIdx D cert r v hvend
  have hentry : ((I.bundle a).cap.nativeEntry si,J_aux D cert (atomVertProj D cert r si)) ∈
      ownerIdealOffers D cert hmst I a := by
    apply List.mem_flatMap.mpr
    refine ⟨si,List.mem_finRange _,List.mem_cons_of_mem _ ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨e,?_,?_⟩
    · simpa only [si,r,atomVertProj_atomVertIdx] using he_adj
    · simp only [he,↓reduceIte,si,r,atomVertProj_atomVertIdx,hhead]
      rw [henter]
  have hq_tight : J_aux D cert (atomVertProj D cert r si) + q.len =
      J_aux D cert (atomVertProj D cert r vi) := by
    simpa only [si,vi,atomVertProj_atomVertIdx,hq,Multigraph.Walk.len_reverse] using htight
  obtain ⟨x,hx,hprot⟩ := ownerIdeal_geodesic_protected D cert hmst I a si vi q hqmin hentry hq_tight
  exact ⟨x,by simpa only [vi,r,atomVertProj_atomVertIdx] using hx,hprot⟩

end SSSP.Auxiliary
