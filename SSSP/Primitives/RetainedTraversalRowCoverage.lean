import SSSP.Primitives.RetainedTraversalStableColumns

/-! Every accepted neighbor in a consumed incidence row is discovered. The
argument follows the actual pointer loop and its actual charged predicate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model RetainedTraversalState
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

 theorem visitIncidence_target_seen (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (frame : RetainedTraversalRowFrame layout current params)
    (accepted : (eligible current (incidenceTargetSpec count_eq handle) (incidenceEdgeSpec count_eq handle)).val=true) :
    (visitIncidence input count_eq eligible handle frame).val.state.ownerAt
      (incidenceTargetSpec count_eq handle)≠0 :=by
  rw [visitIncidence_val]
  dsimp only
  by_cases fresh : frame.state.ownerAt (incidenceTargetSpec count_eq handle)=0
  · simp only [fresh,↓reduceDIte,accepted,↓reduceIte]
    rw [enqueueNeighbor_ownerAt]
    simp only [↓reduceIte]
    exact Nat.ne_of_gt params.code_positive
  · simp only [fresh,↓reduceDIte] <;> exact fresh

 theorem walkRow_coverage (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ handles) (frame : RetainedTraversalRowFrame layout current params)
    (query : Fin handles) (belongs : query∈buckets.chainFrom position)
    (accepted : (eligible current (incidenceTargetSpec count_eq query) (incidenceEdgeSpec count_eq query)).val=true) :
    (walkRow input buckets count_eq eligible position bounded frame).val.state.ownerAt
      (incidenceTargetSpec count_eq query)≠0 :=by
  rw [walkRow]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : position=handles
  · rw [ended,RetainedHandleBuckets.chainFrom_sentinel] at belongs
    exact False.elim (List.not_mem_nil belongs)
  · have active : position < handles :=lt_of_le_of_ne bounded ended
    let handle : Fin handles:=⟨position,active⟩
    let next:=readRetainedScalar buckets.next buckets.next_owned handle
    have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
    have nextBound : next.val ≤ handles :=by rw [next_eq];exact buckets.next_le handle
    let visited:=visitIncidence input count_eq eligible handle frame
    have chain : buckets.chainFrom position=handle::buckets.chainFrom next.val :=by
      rw [next_eq];exact buckets.chainFrom_node handle
    have result : (walkRow input buckets count_eq eligible next.val nextBound visited.val).val.state.ownerAt
        (incidenceTargetSpec count_eq query)≠0 :=by
      rw [chain] at belongs
      rcases List.mem_cons.mp belongs with same|tail
      · subst query
        have seen:=visitIncidence_target_seen input count_eq eligible handle frame accepted
        exact (walkRow_sameAt input buckets count_eq eligible next.val nextBound visited.val
          (incidenceTargetSpec count_eq handle) seen).seen seen
      · exact walkRow_coverage input buckets count_eq eligible next.val nextBound visited.val query tail accepted
    simpa only [buckets.next.span_length_eq,ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val] using result
termination_by handles-position
decreasing_by
  have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
  have advances:=buckets.advances handle
  change position < buckets.link handle at advances
  rw [next_eq]
  omega
end SSSP.Primitives.RetainedTraversalRowFrame
