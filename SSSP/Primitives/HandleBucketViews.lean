import SSSP.Primitives.HandleBucketSemantics

/-! Erased bucket-view transport across different live-inventory indices. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedHandleBuckets
variable {capacity n k : ℕ} {leftLive rightLive : List (ScalarSpan capacity)}

theorem chainFrom_congr (left : RetainedHandleBuckets capacity n k leftLive)
    (right : RetainedHandleBuckets capacity n k rightLive)
    (links : ∀node,left.link node=right.link node) (position : ℕ) :
    left.chainFrom position=right.chainFrom position :=by
  rw [chainFrom,chainFrom]
  split_ifs with active
  · simp only
    rw [links]
    congr 1
    exact chainFrom_congr left right links (right.link ⟨position,active⟩)
  · rfl
termination_by n-position
decreasing_by
  have progress:=left.advances ⟨position,active⟩
  change position<left.link ⟨position,active⟩ at progress
  rw [links] at progress
  have bound:=right.next_le ⟨position,active⟩
  omega

theorem chain_congr (left : RetainedHandleBuckets capacity n k leftLive)
    (right : RetainedHandleBuckets capacity n k rightLive)
    (heads : ∀key,left.head key=right.head key)
    (links : ∀node,left.link node=right.link node) (key : Fin k) :
    left.chain key=right.chain key :=by
  unfold chain
  rw [heads]
  exact chainFrom_congr left right links _
end SSSP.Primitives.RetainedHandleBuckets
