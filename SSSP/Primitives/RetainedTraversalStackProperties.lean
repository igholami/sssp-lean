import SSSP.Primitives.RetainedTraversalStackView

/-! Frame/span/word laws used by the explicit traversal loop. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalStack
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

theorem topLink_le (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.topLink positive).val≤n :=by
  rw [topLink_val]
  exact stack.links_valid ⟨stack.height-1,by
    have h:=stack.nodes.written_le
    have hp : 0<stack.nodes.written:=positive
    change stack.nodes.written-1<n
    omega⟩ (by
      rw [stack.same_height]
      have hp : 0<stack.nodes.written:=positive
      change stack.nodes.written-1<stack.nodes.written
      omega)

theorem push_spans (stack : RetainedTraversalStack capacity n live) (node : Fin n) (link : ℕ)
    (bound : link≤n) (room : stack.height<n) :
    (stack.push node link bound room).val.nodes.span=stack.nodes.span ∧
    (stack.push node link bound room).val.links.span=stack.links.span :=by
  unfold push
  exact ⟨appendRetainedScalarPrefix_span stack.nodes stack.nodes_owned node.val room,
    appendRetainedScalarPrefix_span stack.links stack.links_owned link (by rw [stack.same_height];exact room)⟩

theorem pop_spans (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.pop positive).val.nodes.span=stack.nodes.span ∧
    (stack.pop positive).val.links.span=stack.links.span :=by
  unfold pop
  exact ⟨rfl,rfl⟩

theorem setTopLink_spans (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height)
    (value : ℕ) (bound : value≤n) :
    (stack.setTopLink positive value bound).val.nodes.span=stack.nodes.span ∧
    (stack.setTopLink positive value bound).val.links.span=stack.links.span :=by
  unfold setTopLink
  exact ⟨rfl,rfl⟩

@[simp] theorem setTopLink_height (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height)
    (value : ℕ) (bound : value≤n) : (stack.setTopLink positive value bound).val.height=stack.height :=rfl

theorem push_reverse (stack : RetainedTraversalStack capacity n live) (node : Fin n) (link : ℕ)
    (bound : link≤n) (room : stack.height<n) :
    (stack.push node link bound room).val.frames.reverse=(node.val,link)::stack.frames.reverse :=by
  rw [push_frames]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

theorem setTopLink_decompose (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height)
    (value : ℕ) (bound : value≤n) :
    (stack.setTopLink positive value bound).val.frames=(stack.pop positive).val.frames++
      [((stack.topNode positive).val.val,value)] :=by
  rw [setTopLink_frames,pop_frames,List.set_eq_take_append_cons_drop]
  have inside : stack.height-1<stack.frames.length :=by rw [frames_length];omega
  have complete : stack.height-1+1=stack.frames.length :=by rw [frames_length];omega
  simp only [inside,ite_true,complete,List.drop_length]

theorem setTopLink_reverse (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height)
    (value : ℕ) (bound : value≤n) :
    (stack.setTopLink positive value bound).val.frames.reverse=
      ((stack.topNode positive).val.val,value)::(stack.pop positive).val.frames.reverse :=by
  have split:=congrArg List.reverse (stack.setTopLink_decompose positive value bound)
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] using split
end SSSP.Primitives.RetainedTraversalStack
