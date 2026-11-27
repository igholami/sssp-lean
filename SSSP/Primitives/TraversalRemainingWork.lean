import SSSP.Primitives.RetainedTraversalQueuePreservation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Mathematical charging potential for the real FIFO traversal. This sum
is erased analysis: the implementation never evaluates it or uses it as fuel. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def traversalRemainingWork {n : ℕ} (degree : Fin n→ℕ) (queue : List ℕ) (head : ℕ) : ℕ :=
  ∑vertex : Fin n,if vertex.val∈queue.take head then 0 else degree vertex

 theorem traversalRemainingWork_le {n : ℕ} (degree : Fin n→ℕ) (queue : List ℕ) (head : ℕ) :
    traversalRemainingWork degree queue head ≤ ∑vertex : Fin n,degree vertex :=by
  apply Finset.sum_le_sum
  intro vertex _
  split_ifs <;> omega

 theorem traversalRemainingWork_drop {n : ℕ} (degree : Fin n→ℕ)
    (before after : List ℕ) (head : ℕ) (source : Fin n)
    (progress : after.take (head+1)=before.take head++[source.val])
    (fresh : source.val∉before.take head) :
    traversalRemainingWork degree before head=
      traversalRemainingWork degree after (head+1)+degree source :=by
  classical
  have pointwise (vertex : Fin n) :
      (if vertex.val∈before.take head then 0 else degree vertex)=
        (if vertex.val∈after.take (head+1) then 0 else degree vertex)+
          (if vertex=source then degree source else 0) :=by
    rw [progress]
    by_cases same : vertex=source
    · subst vertex
      simp only [fresh,↓reduceIte,List.mem_append,List.mem_singleton,or_true,ite_true,Nat.zero_add]
    · have different : vertex.val≠source.val :=by intro equal;exact same (Fin.ext equal)
      simp only [same,different,List.mem_append,List.mem_singleton,or_false,↓reduceIte,Nat.add_zero]
  unfold traversalRemainingWork
  simp_rw [pointwise]
  rw [Finset.sum_add_distrib]
  simp
end SSSP.Primitives
