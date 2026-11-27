import SSSP.Routing.RetainedRoutingMergeCore
import SSSP.Routing.RetainedRoutingMergePass
import SSSP.Routing.RetainedRoutingUFUnionAnalysis

/-! Fieldwise erased refinement of one successful physical merge event. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

/-- Mathematical reference only; runtime updates are the actual scalar writes. -/
 def routingKruskalMerged {r : ℕ} (reference : KruskalState r) (u v : Fin r)
    (node : Fin (2*r)) (weight : ℝ) (band : ℕ) : KruskalState r :=
  let result:=(slUnion reference.uf u v).val
  { uf:=result.2.2.2
    compRoot:=Function.update reference.compRoot result.2.1 node
    parent:=Function.update (Function.update reference.parent (reference.compRoot result.2.1) (some node))
      (reference.compRoot result.2.2.1) (some node)
    mergeWeight:=Function.update reference.mergeWeight node weight
    mergeBand:=Function.update reference.mergeBand node band
    nextNode:=reference.nextNode+1
    forestRev:=(u,v)::reference.forestRev }

 theorem routingMergeStep_success {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) {E : Finset (Sym2 (Fin r))}
    (inv : SLInv E reference.uf) (u v : Fin r) (weight : ℝ) (band : ℕ) (row : Fin count)
    (merged : (state.uf.unite u v).val.merged=true)
    (capacity : state.selectedCount<state.nodeBase) :
    ∃node : Fin (2*r),node.val=reference.nextNode ∧
      RoutingMergeCoreRefines (state.step u v weight band row).val
        (routingKruskalMerged reference u v node weight band) :=by
  have room : reference.nextNode<2*r :=by
    have baseEq:=state.nodeBase_eq
    have nextEq:=core.nextNode
    omega
  let node : Fin (2*r):=⟨reference.nextNode,room⟩
  have nodeEq (bound : state.nodeBase+state.selectedCount<2*r) :
      (⟨state.nodeBase+state.selectedCount,bound⟩ : Fin (2*r))=node :=Fin.ext core.nextNode
  obtain ⟨typed,same⟩:=core.uf
  have metadata:=RoutingUFColumns.unite_metadata typed u v
  rw [same] at metadata
  have winnerEq:=congrArg (fun triple : Bool×Fin r×Fin r=>triple.2.1) metadata
  have loserEq:=congrArg (fun triple : Bool×Fin r×Fin r=>triple.2.2) metadata
  have newUF:=RoutingUFColumns.unite_refines typed inv u v
  rw [same] at newUF
  refine ⟨node,rfl,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [RoutingMergeColumns.step_uf]
    exact newUF
  · intro c
    simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
      Comp.wordLt_val,decide_eq_true_eq,capacity,readRetainedScalar_val,writeRetainedScalar_at]
    simp only [winnerEq,core.componentNode,nodeEq,routingKruskalMerged,Function.update_apply]
    clear nodeEq
    split_ifs <;> simp_all only [eq_comm,node]
  · intro x
    simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
      Comp.wordLt_val,decide_eq_true_eq,capacity,readRetainedScalar_val,writeRetainedScalar_at]
    simp only [winnerEq,loserEq,core.componentNode,core.parent,core.nextNode,routingKruskalMerged,
      Function.update_apply,routingMergeParentCode]
    clear nodeEq
    split_ifs <;> simp_all only [eq_comm,node]
  · intro x
    simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
      Comp.wordLt_val,decide_eq_true_eq,capacity,readRetainedScalar_val,writeRetainedScalar_at]
    simp only [nodeEq,core.weight,routingKruskalMerged,Function.update_apply]
    clear nodeEq
    split_ifs <;> simp_all only [eq_comm,node]
  · intro x
    simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
      Comp.wordLt_val,decide_eq_true_eq,capacity,readRetainedScalar_val,writeRetainedScalar_at]
    simp only [nodeEq,core.band,routingKruskalMerged,Function.update_apply]
    clear nodeEq
    split_ifs <;> simp_all only [eq_comm,node]
  · simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
      Comp.wordLt_val,decide_eq_true_eq,capacity,routingKruskalMerged]
    have nextEq:=core.nextNode
    omega
  · simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
      Comp.wordLt_val,decide_eq_true_eq,capacity]
    have baseEq:=state.nodeBase_eq
    omega

end SSSP.Routing
