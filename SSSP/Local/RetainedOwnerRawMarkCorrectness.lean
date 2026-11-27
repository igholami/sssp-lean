import SSSP.Local.RetainedOwnerSeparatorRunRefinement

/-! Paper separator correctness for the physical postorder sweep. The two
initial-cell conditions are discharged by the actual column initializer at
its production callsite; no operation count is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem run_marked_correct (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (initial : State input)
    (pending : ∀v,initial.pendingValue v=1) (marked : ∀v,initial.markedValue v=false) (v : Fin G.n) :
    (run input blockWord G.n (by rw [input.graph.nWord_eq]) initial).val.markedValue v=
      (rootedOfTree T root).isPostMark blockWord v :=by
  let order:=input.order.cells.toList
  let rank : Fin G.n→ℕ:=fun v=>G.n-order.idxOf v
  let logical : SeparatorState G.n:={returned:=fun _=>0,total:=fun _=>0,marked:=fun _=>false}
  have orderLength : order.length=G.n :=by simp only [order,Array.length_toList,input.order.size_eq]
  have orderNodup : order.Nodup:=input.order_perm.symm.nodup (List.nodup_finRange _)
  have cover : ∀v : Fin G.n,v∈order :=fun v=>input.order_perm.mem_iff.mpr (List.mem_finRange v)
  have indexBound : ∀v : Fin G.n,order.idxOf v<G.n :=by
    intro v
    have h:=List.idxOf_lt_length_of_mem (cover v)
    omega
  have sorted : order.reverse.Pairwise fun u v=>rank u<rank v :=by
    apply List.pairwise_reverse.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    dsimp only [rank]
    rw [orderNodup.idxOf_getElem i hi,orderNodup.idxOf_getElem j hj]
    omega
  have parentRank : ∀c p : Fin G.n,(rootedOfTree T root).parent c=some p → rank c<rank p :=by
    intro c p parent
    have h:=input.order_before c p parent
    change order.idxOf p<order.idxOf c at h
    have bound:=indexBound c
    change G.n-order.idxOf c<G.n-order.idxOf p
    omega
  have initialInv : SeparatorInv (rootedOfTree T root) blockWord order.reverse logical :=by
    intro u absent
    exact False.elim (absent (List.mem_reverse.mpr (cover u)))
  have logicalCorrect:=separatorLoop_correct (rootedOfTree T root) (rootedOfTree T root).children
    (fun _=>rfl) blockWord rank parentRank order.reverse sorted logical initialInv
  have relation : SeparatorRefines input initial logical :=by
    constructor
    · intro u
      change initial.pendingValue u=1+(((rootedOfTree T root).children u).map fun _=>0).sum
      simpa using pending u
    · exact marked
  have physicalCorrect:=run_refines_separator input blockWord G.n (by rw [input.graph.nWord_eq])
    initial logical relation (by intro u hu;rfl)
  have takeAll : order.take G.n=order :=List.take_of_length_le (by omega)
  have physicalMark:=physicalCorrect.2 v
  change (run input blockWord G.n _ initial).val.markedValue v=
    (separatorLoop (rootedOfTree T root).children blockWord (order.take G.n).reverse logical).val.marked v at physicalMark
  rw [takeAll] at physicalMark
  exact physicalMark.trans (logicalCorrect v (by simp)).2.2

end SSSP.Local.RetainedOwnerResidual
