import SSSP.Primitives.RetainedTraversalStep

/-! FIFO traversal to exhaustion. Termination uses an erased finite-vertex
argument; the runtime guard, queue cursor advance and recursive calls are
charged at their actual occurrence. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

noncomputable def drain (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) : Comp (RetainedTraversalState G layout) :=
  (Comp.wordLt state.headWord state.queue.written).bindCertified fun tested comparison=>
  (Comp.branchValue tested).bindCertified fun selected selection=>
    if active : selected=true then
      have pending : state.headWord < state.queue.written :=by
        have same : selected=decide (state.headWord < state.queue.written) :=selection.trans comparison
        rw [same] at active
        exact of_decide_eq_true active
      (state.step input buckets count_eq node_eq eligible pending).bindCertified fun next same=>
        Comp.bind (Comp.emit .call ()) fun _=>drain input buckets count_eq node_eq eligible next.val
    else Comp.pure state
termination_by G.n-state.headWord
decreasing_by
  have advanced:=next.property
  have within:=state.queue.written_le
  omega

 theorem drain_exhausted (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) :
    (drain input buckets count_eq node_eq eligible state).val.headWord=
      (drain input buckets count_eq node_eq eligible state).val.queue.written :=by
  rw [drain]
  simp only [Comp.bindCertified_val,Comp.wordLt_val,Comp.branchValue_val]
  by_cases active : state.headWord < state.queue.written
  · simp only [active,decide_true,↓reduceDIte,Comp.bindCertified_val,Comp.bind_val',Comp.emit_val]
    exact drain_exhausted input buckets count_eq node_eq eligible
      (state.step input buckets count_eq node_eq eligible active).val.val
  · simp only [active,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val]
    have bounded:=state.head_le
    omega
termination_by G.n-state.headWord
decreasing_by
  have advanced:=(state.step input buckets count_eq node_eq eligible active).val.property
  have within:=state.queue.written_le
  omega
end SSSP.Primitives.RetainedTraversalState
