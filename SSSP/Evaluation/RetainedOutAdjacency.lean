import SSSP.Evaluation.RetainedHierarchy

/-! Physical outgoing-arc links for relaxation. Zero terminates a chain;
arc e is represented by the stored word e+1. Arc lists appear exclusively in
proofs, where permutation is sufficient and preserves physical row order. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

inductive StoredArcChain {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (next : OwnedEvalColumn capacity live ℕ D.M) :
    ℕ → List (Fin D.M) → Prop
  | nil : StoredArcChain next 0 []
  | cons (e : Fin D.M) (rest : List (Fin D.M)) : StoredArcChain next (next.view e) rest →
      StoredArcChain next (e.val+1) (e::rest)

structure RetainedOutAdjacency {phys : Multigraph} (D : StateGraph phys)
    (capacity : ℕ) (live : List (ScalarSpan capacity)) where
  head : OwnedEvalColumn capacity live ℕ D.N
  next : OwnedEvalColumn capacity live ℕ D.M
  head_bound : ∀ x,head.view x≤D.M
  next_bound : ∀ e,next.view e≤D.M
  columns_disjoint : ScalarSpan.Disjoint head.table.span next.table.span
  chains : ∀ x,∃ edges,StoredArcChain next (head.view x) edges ∧ edges.Perm (D.outAdj x)

end SSSP.Evaluation
