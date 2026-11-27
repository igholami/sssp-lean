import SSSP.Primitives.SFMStateRefresh

/-! Correctness of the executed per-node refresh. These are semantic relations
on the returned scalar columns, rather than a replacement cache constructor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

/-- Exactly the two writable node-cache columns may change. Routing, keys,
owner handles and the retained descriptor stream remain the same objects. -/
def NodeColumnsUpdate {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (before after : RegisterDyadicState capacity slots k live) : Prop :=
  ∃ minimum : RegisterKeyColumns capacity before.layout.nodes k live,
    ∃ members : SFMHandleColumn capacity slots before.layout.nodes live,
    ∃ finiteSpan : minimum.finite.span=before.nodeMinimum.finite.span,
    ∃ positiveSpan : minimum.positive.span=before.nodeMinimum.positive.span,
    ∃ negativeSpan : minimum.negative.span=before.nodeMinimum.negative.span,
    ∃ indexSpan : minimum.index.span=before.nodeMinimum.index.span,
    ∃ membersSpan : members.table.span=before.nodeOf.table.span,
      after=before.withNodeColumns minimum members finiteSpan positiveSpan negativeSpan indexSpan membersSpan

theorem NodeColumnsUpdate.refl {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) : NodeColumnsUpdate state state :=
  ⟨state.nodeMinimum,state.nodeOf,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem NodeColumnsUpdate.trans {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {first middle last : RegisterDyadicState capacity slots k live}
    (left : NodeColumnsUpdate first middle) (right : NodeColumnsUpdate middle last) :
    NodeColumnsUpdate first last := by
  rcases left with ⟨one,membersOne,hf,hp,hn,hi,hm,rfl⟩
  rcases right with ⟨two,membersTwo,jf,jp,jn,ji,jm,rfl⟩
  exact ⟨two,membersTwo,jf.trans hf,jp.trans hp,jn.trans hn,ji.trans hi,jm.trans hm,rfl⟩

theorem refreshNode_update {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    NodeColumnsUpdate state (state.refreshNode node proper bounded).val := by
  unfold refreshNode
  simp only [Comp.bindCertified_val,Comp.invoke_val,Comp.pure_val]
  exact ⟨_,_,_,_,_,_,_,rfl⟩

/-- The stored key is attained in the node interval and bounds all its keys. -/
def NodeMinimumCorrect {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes) : Prop :=
  (∃ i : Fin slots,(state.layout.lower.view node).val ≤ i.val ∧
    i.val<(state.layout.upper.view node).val ∧
    (state.nodeMinimum.entry node).denote=(state.keys.entry i).denote) ∧
  ∀ i : Fin slots,(state.layout.lower.view node).val ≤ i.val →
    i.val<(state.layout.upper.view node).val →
    (state.nodeMinimum.entry node).denote≤(state.keys.entry i).denote

theorem refreshNode_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    NodeMinimumCorrect (state.refreshNode node proper bounded).val node := by
  change (∃ i : Fin slots,(state.layout.lower.view node).val ≤ i.val ∧
    i.val<(state.layout.upper.view node).val ∧
    ((state.refreshNode node proper bounded).val.nodeMinimum.entry node).denote=(state.keys.entry i).denote) ∧ _
  rw [refreshNode_minimum]
  exact scanRegisterRange_correct state.keys ⟨(state.layout.lower.view node).val,by omega⟩
    (state.layout.upper.view node).val proper bounded

theorem refreshNode_other_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node other : Fin state.layout.nodes)
    (different : node≠other)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    (state.refreshNode node proper bounded).val.nodeMinimum.entry other=state.nodeMinimum.entry other := by
  simp only [refreshNode,Comp.bindCertified_val,Comp.invoke_val,SFMHandleColumn.read_val,
    Comp.pure_val,withNodeColumns]
  exact RegisterKeyColumns.write_other _ node other _ different

/-- Refreshing one exposed node preserves every other valid node minimum. -/
theorem refreshNode_preserves_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node other : Fin state.layout.nodes)
    (different : node≠other)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots)
    (correct : NodeMinimumCorrect state other) :
    NodeMinimumCorrect (state.refreshNode node proper bounded).val other := by
  change (∃ i : Fin slots,(state.layout.lower.view other).val ≤ i.val ∧
    i.val<(state.layout.upper.view other).val ∧
    ((state.refreshNode node proper bounded).val.nodeMinimum.entry other).denote=(state.keys.entry i).denote) ∧ _
  rw [refreshNode_other_minimum state node other different proper bounded]
  exact correct

end RegisterDyadicState
end SSSP.Primitives
