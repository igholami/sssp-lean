import SSSP.Primitives.RetainedTraversalQueueFacts

/-! Actual discovery stores. Parent/depth words are supplied computed
registers; their bounds are erased certificates. The primitive trace writes
each current column and appends the vertex ID to the actual queue prefix. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

@[inline] def enqueue (state : RetainedTraversalState G layout) (vertex : Fin G.n)
    (code parentCode edgeCode depthWord : ℕ)
    (positive : 0 < code) (codeBound : code ≤ G.n) (parentBound : parentCode ≤ G.n)
    (edgeBound : edgeCode ≤ G.m) (depthBound : depthWord ≤ state.queue.written)
    (unseen : state.owner.cells[vertex.val]'(by rw [state.owner.size_eq];exact vertex.isLt) = 0) :
    Comp (RetainedTraversalState G layout) :=by
  have room:=state.queue_room vertex unseen
  let owner:=writeRetainedScalar state.owner state.owner_owned vertex code
  let parent:=writeRetainedScalar state.parent state.parent_owned vertex parentCode
  let edge:=writeRetainedScalar state.edge state.edge_owned vertex edgeCode
  let depth:=writeRetainedScalar state.depth state.depth_owned vertex depthWord
  let queue:=appendRetainedScalarPrefix state.queue state.queue_owned vertex.val room
  have newView : traversalQueueView queue.val=traversalQueueView state.queue++[vertex.val] :=
    traversalQueueView_append state.queue state.queue_owned vertex.val room
  have absent : vertex.val ∉ traversalQueueView state.queue :=by
    intro member
    exact (state.owner_iff vertex).mpr member unseen
  refine ⟨{
    queue:=queue.val
    owner:=owner.val
    parent:=parent.val
    edge:=edge.val
    depth:=depth.val
    queue_span:=by rw [appendRetainedScalarPrefix_span];exact state.queue_span
    owner_span:=by rw [writeRetainedScalar_span];exact state.owner_span
    parent_span:=by rw [writeRetainedScalar_span];exact state.parent_span
    edge_span:=by rw [writeRetainedScalar_span];exact state.edge_span
    depth_span:=by rw [writeRetainedScalar_span];exact state.depth_span
    headWord:=state.headWord
    head_le:=by have h:=state.head_le;rw [appendRetainedScalarPrefix_written];omega
    queue_valid:=?_
    queue_nodup:=?_
    owner_iff:=?_
    owner_bound:=?_
    parent_bound:=?_
    edge_bound:=?_
    depth_bound:=?_ },owner.trace++parent.trace++edge.trace++depth.trace++queue.trace⟩
  · intro value member
    rw [newView] at member
    rcases List.mem_append.mp member with old|fresh
    · exact state.queue_valid value old
    · have same:=List.mem_singleton.mp fresh
      simpa only [same] using vertex.isLt
  · rw [newView]
    apply List.nodup_append.mpr
    refine ⟨state.queue_nodup,by simp,?_⟩
    intro a member b single equal
    have same : a=vertex.val:=equal.trans (List.mem_singleton.mp single)
    exact absent (same ▸ member)
  · intro node
    rw [writeRetainedScalar_at,newView]
    by_cases same : vertex=node
    · subst node;simp [Nat.ne_of_gt positive]
    · have different : node.val≠vertex.val :=by intro equal;exact same (Fin.ext equal.symm)
      simpa only [same,↓reduceIte,List.mem_append,List.mem_singleton,different,or_false] using state.owner_iff node
  · intro node
    rw [writeRetainedScalar_at]
    split_ifs
    · exact codeBound
    · exact state.owner_bound node
  · intro node
    rw [writeRetainedScalar_at]
    split_ifs
    · exact parentBound
    · exact state.parent_bound node
  · intro node
    rw [writeRetainedScalar_at]
    split_ifs
    · exact edgeBound
    · exact state.edge_bound node
  · intro node discovered
    rw [writeRetainedScalar_at] at discovered
    rw [writeRetainedScalar_at,appendRetainedScalarPrefix_written]
    by_cases same : vertex=node
    · simpa only [same,↓reduceIte] using Nat.lt_succ_of_le depthBound
    · simp only [same,↓reduceIte] at discovered ⊢
      exact (state.depth_bound node discovered).trans (Nat.lt_succ_self _)
end SSSP.Primitives.RetainedTraversalState
