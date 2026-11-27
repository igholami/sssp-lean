import SSSP.Local.RetainedOwnerComponentStepSemantics

/-! The parent-before-child invariant for component labeling. The target and
rank maps here are erased mathematical specifications, never runtime getters. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

def ComponentRecurrence (input : RetainedMSTSelectionInput G T root capacity live)
    (source : State input) (target : Fin G.n→Fin G.n) : Prop :=
  ∀v,target v=if source.markedValue v then v else
    match (rootedOfTree T root).parent v with
    | none=>v
    | some p=>if source.markedValue p then v else target p

 theorem readOrder_rank (input : RetainedMSTSelectionInput G T root capacity live)
    (cursor : ℕ) (bound : cursor<G.n) :
    input.order.cells.toList.idxOf (input.readOrder ⟨cursor,bound⟩).val=cursor :=by
  have nodup:=input.order_perm.symm.nodup (List.nodup_finRange G.n)
  have result:=nodup.idxOf_getElem cursor (by
    simp only [Array.length_toList,input.order.size_eq]
    exact bound)
  simpa only [RetainedMSTSelectionInput.readOrder,readRetainedScalar_val,Array.getElem_toList] using result

 theorem componentStep_invariant (input : RetainedMSTSelectionInput G T root capacity live)
    (state : ComponentState input) (target : Fin G.n→Fin G.n)
    (recurrence : ComponentRecurrence input state.source target)
    (cursor : ℕ) (bound : cursor<G.n)
    (correct : ∀u,input.order.cells.toList.idxOf u<cursor→state.labelValue u=target u) :
    ∀u,input.order.cells.toList.idxOf u<cursor+1→
      (componentStep input state (input.readOrder ⟨cursor,bound⟩).val).val.labelValue u=target u :=by
  let vertex:=(input.readOrder ⟨cursor,bound⟩).val
  have rank : input.order.cells.toList.idxOf vertex=cursor:=readOrder_rank input cursor bound
  have vertexCorrect : (componentStep input state vertex).val.labelValue vertex=target vertex :=by
    rw [componentStep_value]
    simp only [↓reduceIte]
    rw [recurrence vertex]
    by_cases marked : state.source.markedValue vertex=true
    · simp only [marked,↓reduceIte]
    · simp only [marked,↓reduceIte]
      cases parent : (rootedOfTree T root).parent vertex with
      | none=>rfl
      | some p=>
          simp only [parent]
          by_cases markedParent : state.source.markedValue p=true
          · simp only [markedParent,↓reduceIte]
          · simp only [markedParent,↓reduceIte]
            apply correct p
            rw [←rank]
            exact input.order_before vertex p parent
  intro u earlier
  change (componentStep input state vertex).val.labelValue u=target u
  by_cases same : vertex=u
  · subst u;exact vertexCorrect
  · rw [componentStep_value,if_neg same]
    apply correct u
    have neRank : input.order.cells.toList.idxOf u≠cursor :=by
      intro equality
      have ne : u=vertex:=(List.idxOf_inj (input.order_perm.mem_iff.mpr (List.mem_finRange u))).mp (equality.trans rank.symm)
      exact same ne.symm
    omega

end SSSP.Local.RetainedOwnerResidual
