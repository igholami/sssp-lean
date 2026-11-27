import SSSP.Primitives.SFMDescriptorCoverage
import SSSP.Primitives.BlockRoutingArithmetic

/-! Erased correspondence between stored interval words and the paper's
level/index dyadic nodes. Logs and division below are mathematical views
only: descriptor traversal and splitting never evaluate this function. -/
set_option autoImplicit false
namespace SSSP.Primitives

noncomputable def storedDyadicNode {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (node : Fin nodes) : DyadicNode :=
  let width := (routing.upper.view node).val-(routing.lower.view node).val
  ⟨Nat.clog 2 width,(routing.lower.view node).val/width⟩

theorem storedDyadicNode_aligned {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (node : Fin nodes) (height idx : ℕ)
    (tree : routing.CompleteTree node (idx*2^height) height) :
    storedDyadicNode routing node=⟨height,idx⟩ := by
  have bounds:=tree.bounds
  have width : (routing.upper.view node).val-(routing.lower.view node).val=2^height := by
    simpa only [bounds.1,bounds.2] using Nat.add_sub_cancel_left (idx*2^height) (2^height)
  have division : (idx*2^height)/2^height=idx := blockRoutingQuot_eq (2^height) idx 0 (idx*2^height)
    (by have h:=Nat.two_pow_pos height;omega) (by omega) (Nat.two_pow_pos height)
  simp only [storedDyadicNode,width]
  rw [bounds.1,Nat.clog_pow 2 height (by omega),division]


/-- The mathematical dyadic decomposition is exactly the semantic view of
stored node IDs appended by the physical descriptor traversal. -/
theorem storedDescriptorNodes_eq {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root : Fin nodes)
    (height idx lower upper : ℕ) (tree : routing.CompleteTree root (idx*2^height) height) :
    (descriptorNodesReference routing lower upper height root).map (storedDyadicNode routing)=
      dyadicDecompFrom height idx lower upper := by
  induction height generalizing root idx with
  | zero=>
    have bounds:=tree.bounds
    have low : (routing.lower.view root).val=idx := by simpa only [pow_zero,Nat.mul_one] using bounds.1
    have high : (routing.upper.view root).val=idx+1 := by simpa only [pow_zero,Nat.mul_one] using bounds.2
    have ghost:=storedDyadicNode_aligned routing root 0 idx tree
    rw [descriptorNodesReference,dyadicDecompFrom]
    simp only [pow_zero,Nat.mul_one,low,high]
    by_cases before : idx+1 ≤ lower
    · simp [before,ghost]
    · by_cases after : upper ≤ idx
      · simp [before,after,ghost]
      · have full : lower ≤ idx ∧ idx+1 ≤ upper := by omega
        simp [before,after,full,ghost]
  | succ height ih=>
    have bounds:=tree.bounds
    have low : (routing.lower.view root).val=idx*2^(height+1) := bounds.1
    have high : (routing.upper.view root).val=(idx+1)*2^(height+1) := by rw [bounds.2];ring
    have ghost:=storedDyadicNode_aligned routing root (height+1) idx tree
    have leftTree:=tree.2.2.2.2.1
    have rightTree:=tree.2.2.2.2.2
    have leftBase : idx*2^(height+1)=(2*idx)*2^height := by rw [pow_succ];ring
    have rightBase : idx*2^(height+1)+2^height=(2*idx+1)*2^height := by rw [pow_succ];ring
    rw [leftBase] at leftTree
    rw [rightBase] at rightTree
    have left:=ih (routing.left.view root) (2*idx) leftTree
    have right:=ih (routing.right.view root) (2*idx+1) rightTree
    rw [descriptorNodesReference,dyadicDecompFrom]
    simp only [low,high]
    by_cases before : (idx+1)*2^(height+1) ≤ lower
    · simp [before,ghost]
    · by_cases after : upper ≤ idx*2^(height+1)
      · simp [before,after,ghost]
      · by_cases full : lower ≤ idx*2^(height+1) ∧ (idx+1)*2^(height+1) ≤ upper
        · simp [before,after,full,ghost]
        · simp [before,after,full,List.map_append,left,right]

end SSSP.Primitives
