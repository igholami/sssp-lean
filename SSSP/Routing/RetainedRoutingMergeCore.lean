import SSSP.Routing.RetainedRoutingMergeInitialization

/-! Erased interpretation of the scalar merge-forest columns. No reference
parent, root or weight function is executed by a retained implementation. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def routingMergeParentCode {r : ℕ} : Option (Fin (2*r))→ℕ
  | none=>0
  | some p=>p.val+1

structure RoutingMergeCoreRefines {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (current : RoutingMergeColumns capacity r live) (reference : KruskalState r) : Prop where
  uf : current.uf.Refines reference.uf
  componentNode : ∀c : Fin r,current.componentNode.cells[c.val]'(by rw [current.componentNode.size_eq];exact c.isLt)=reference.compRoot c
  parent : ∀v : Fin (2*r),current.parentCode.cells[v.val]'(by rw [current.parentCode.size_eq];exact v.isLt)=routingMergeParentCode (reference.parent v)
  weight : ∀v : Fin (2*r),current.mergeWeight.cells[v.val]'(by rw [current.mergeWeight.size_eq];exact v.isLt)=reference.mergeWeight v
  band : ∀v : Fin (2*r),current.mergeBand.cells[v.val]'(by rw [current.mergeBand.size_eq];exact v.isLt)=reference.mergeBand v
  nextNode : current.nodeBase+current.selectedCount=reference.nextNode
  count_le : current.selectedCount≤r

 theorem buildRoutingMergeColumns_core {capacity : ℕ} (r : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity) :
    RoutingMergeCoreRefines (buildRoutingMergeColumns r before live bounded disjoint space).val.current (kruskalInit r) :=by
  let data:=(buildRoutingMergeColumns r before live bounded disjoint space).val
  refine ⟨data.uf_initial,?_,?_,?_,?_,?_,?_⟩
  · intro c
    apply Fin.ext
    exact data.node_initial c
  · intro v
    exact data.parent_initial v
  · intro v
    exact data.weight_initial v
  · intro v
    exact data.band_initial v
  · change data.current.nodeBase+data.current.selectedCount=r
    rw [data.selected_zero,data.current.nodeBase_eq,Nat.add_zero]
  · rw [data.selected_zero]
    exact Nat.zero_le _

end SSSP.Routing
