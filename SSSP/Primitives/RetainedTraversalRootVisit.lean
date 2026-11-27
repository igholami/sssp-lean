import SSSP.Primitives.RetainedTraversalComponentStart

/-! Discover a new traversal component only when its actual owner cell is zero.
Root codes and the initial queue entry are computed by charged word operations;
the same retained columns and work potential are reused across components. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

noncomputable def visitRoot (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (source : Fin G.n) : Comp (RetainedTraversalState G layout) :=
  (readRetainedScalar state.owner state.owner_owned source).bindCertified fun owner sameOwner=>
  (Comp.wordEq owner 0).bindCertified fun tested comparison=>
  (Comp.branchValue tested).bindCertified fun selected selection=>
    if fresh : selected=true then
      have unseen : state.owner.cells[source.val]'(by rw [state.owner.size_eq];exact source.isLt)=0 :=by
        have equal : selected=decide (owner=0) :=selection.trans comparison
        rw [equal] at fresh
        have isZero : owner=0 :=of_decide_eq_true fresh
        exact (sameOwner.trans (readRetainedScalar_val _ _ _)).symm.trans isZero
      (Comp.wordAdd source.val 1).bindCertified fun code sameCode=>
        have positive : 0 < code :=by rw [sameCode];change 0 < source.val+1;omega
        have fits : code ≤ G.n :=by rw [sameCode];change source.val+1 ≤ G.n;omega
        Comp.bind (Comp.invoke fun _=>state.startComponent source code positive fits unseen) fun started=>
          Comp.invoke fun _=>started.drain input buckets count_eq node_eq eligible
    else Comp.pure state
end SSSP.Primitives.RetainedTraversalState
