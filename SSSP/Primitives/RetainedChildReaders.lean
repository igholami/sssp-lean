import SSSP.Primitives.RetainedChildLists

/-! Value and word-bound laws of the actual child head/link readers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedChildLists
open SSSP.Model
variable {capacity n : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

@[simp] theorem first_val (children : RetainedChildLists parents before live) (vertex : Fin n) :
    (children.first vertex).val=children.buckets.head
      ⟨vertex.val+1,by rw [children.keyCount_eq];have:=vertex.isLt;omega⟩ :=by
  simp only [first,Comp.bindProduced_val,Comp.wordAdd_val,readRetainedScalar_val]
  rfl

@[simp] theorem follow_val (children : RetainedChildLists parents before live) (vertex : Fin n) :
    (children.follow vertex).val=children.buckets.link vertex :=by
  simp only [follow,readRetainedScalar_val]
  rfl

theorem first_le (children : RetainedChildLists parents before live) (vertex : Fin n) :
    (children.first vertex).val≤n :=by
  rw [first_val]
  exact children.buckets.head_le _

theorem follow_le (children : RetainedChildLists parents before live) (vertex : Fin n) :
    (children.follow vertex).val≤n :=by
  rw [follow_val]
  exact children.buckets.next_le _

theorem first_chain (children : RetainedChildLists parents before live) (vertex : Fin n) :
    children.buckets.chainFrom (children.first vertex).val=children.buckets.chain
      ⟨vertex.val+1,by rw [children.keyCount_eq];have:=vertex.isLt;omega⟩ :=by
  rw [first_val]
  rfl

theorem follow_chain (children : RetainedChildLists parents before live) (vertex : Fin n) :
    children.buckets.chainFrom vertex.val=vertex::children.buckets.chainFrom (children.follow vertex).val :=by
  rw [follow_val]
  exact children.buckets.chainFrom_node vertex
end SSSP.Primitives.RetainedChildLists
