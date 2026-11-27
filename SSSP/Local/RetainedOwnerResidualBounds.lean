import SSSP.Local.RetainedOwnerSeparatorRefinement

/-! Magnitude bounds for owner residual words. They are derived from the
paper's subtree accounting, independently of the operation-count proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem sum_pointwise_le {α : Type} (xs : List α) (f g : α→ℕ) (bound : ∀a,f a≤g a) :
    (xs.map f).sum≤(xs.map g).sum :=by
  induction xs with
  | nil=>exact le_rfl
  | cons a xs ih=>
      have h:=bound a
      simp only [List.map_cons,List.sum_cons]
      omega

 theorem residual_sum_le_nodes (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (v : Fin G.n) : (rootedOfTree T root).resSum blockWord v≤ input.graph.nWord :=by
  let F:=rootedOfTree T root
  have childBound : ∀u,F.resReturn blockWord u≤F.subtreeSize u :=by
    intro u
    have h:=F.postMarkCount_accounting blockWord u
    omega
  have sumBound:=sum_pointwise_le (F.children v) (F.resReturn blockWord) F.subtreeSize childBound
  have subtreeBound : F.subtreeSize v≤G.n :=by
    rw [F.subtreeSize_eq_card_descSet v]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (F.descSet v)
  have sumEq:=F.resSum_eq blockWord v
  have sizeEq:=F.subtreeSize_eq v
  change F.resSum blockWord v≤ input.graph.nWord
  rw [input.graph.nWord_eq]
  omega

 theorem pending_word_bound (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (state : State input) (returned : Fin G.n→ℕ)
    (invariant : PendingInvariant input state returned)
    (residualBound : ∀u,returned u≤(rootedOfTree T root).resReturn blockWord u) (v : Fin G.n) :
    state.pendingValue v≤ input.graph.nWord :=by
  have sumBound:=sum_pointwise_le ((rootedOfTree T root).children v) returned
    ((rootedOfTree T root).resReturn blockWord) residualBound
  have eq:=invariant v
  have fullEq:=(rootedOfTree T root).resSum_eq blockWord v
  have fullBound:=residual_sum_le_nodes input blockWord v
  omega

end SSSP.Local.RetainedOwnerResidual
