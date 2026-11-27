import SSSP.Primitives.RetainedTraversalStack

/-! Proof-only frame-list view of the explicit scalar stack. Runtime traversal
uses topNode/topLink and the mutation primitives, never this list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalStack
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

def frames (stack : RetainedTraversalStack capacity n live) : List (ℕ×ℕ) :=
  List.ofFn fun i : Fin stack.height=>
    (stack.nodes.cells[i.val]'(by have:=stack.nodes.written_le;have:=i.isLt;change i.val<stack.nodes.cells.size;rw [stack.nodes.size_eq];change i.val<stack.nodes.written at this;omega),
     stack.links.cells[i.val]'(by have:=stack.nodes.written_le;have:=i.isLt;rw [stack.links.size_eq];change i.val<stack.nodes.written at this;omega))

@[simp] theorem frames_length (stack : RetainedTraversalStack capacity n live) :
    stack.frames.length=stack.height :=List.length_ofFn

@[simp] theorem topNode_val (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.topNode positive).val.val=
      stack.nodes.cells[stack.height-1]'(by rw [stack.nodes.size_eq];have h:=stack.nodes.written_le;have hp : 0<stack.nodes.written:=positive;change stack.nodes.written-1<n;omega) :=by
  simp only [topNode,SSSP.Model.Comp.bindProduced_val,SSSP.Model.Comp.wordSub_val,
    SSSP.Model.Comp.pure_val,readRetainedScalarPrefix_val]

@[simp] theorem topLink_val (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.topLink positive).val=
      stack.links.cells[stack.height-1]'(by rw [stack.links.size_eq];have h:=stack.nodes.written_le;have hp : 0<stack.nodes.written:=positive;change stack.nodes.written-1<n;omega) :=by
  simp only [topLink,SSSP.Model.Comp.bindProduced_val,SSSP.Model.Comp.wordSub_val,
    readRetainedScalarPrefix_val,stack.same_height]

theorem push_frames (stack : RetainedTraversalStack capacity n live) (node : Fin n) (link : ℕ)
    (link_bound : link≤n) (room : stack.height<n) :
    (stack.push node link link_bound room).val.frames=stack.frames++[(node.val,link)] :=by
  unfold frames
  simp only [push,appendRetainedScalarPrefix_written,appendRetainedScalarPrefix_cells]
  rw [List.ofFn_succ_last]
  congr 1
  · congr 1
    funext i
    have old : stack.nodes.written≠i.val :=by have h:=i.isLt;change i.val<stack.nodes.written at h;omega
    simp only [Array.getElem_set,Fin.val_castSucc,old,↓reduceIte,stack.same_height]
  · simp only [Array.getElem_set,Fin.val_last,↓reduceIte,stack.same_height]

theorem pop_frames_length (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.pop positive).val.frames.length+1=stack.frames.length :=by
  simp only [frames_length,pop_height]
theorem pop_frames (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.pop positive).val.frames=stack.frames.take (stack.height-1) :=by
  apply List.ext_getElem
  · simp only [frames_length,List.length_take]
    change stack.height-1=min (stack.height-1) stack.height
    exact (Nat.min_eq_left (Nat.sub_le _ _)).symm
  · intro i hi hj
    simp only [frames,List.getElem_ofFn,List.getElem_take]
    rfl

theorem setTopLink_frames (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height)
    (value : ℕ) (value_bound : value≤n) :
    (stack.setTopLink positive value value_bound).val.frames=
      stack.frames.set (stack.height-1) ((stack.topNode positive).val.val,value) :=by
  apply List.ext_getElem
  · simp only [frames_length,List.length_set]
    rfl
  · intro i hi hj
    simp only [frames,List.getElem_ofFn,List.getElem_set,topNode_val]
    simp only [setTopLink,writeRetainedScalarPrefix_cells,Array.getElem_set,
      SSSP.Model.Comp.wordSub_val,stack.same_height]
    split_ifs with same
    · have sameIndex : i=stack.height-1 :=by simpa only [height] using same.symm
      simp only [sameIndex]
    · rfl

theorem top_decompose (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    stack.frames=(stack.pop positive).val.frames++
      [((stack.topNode positive).val.val,(stack.topLink positive).val)] :=by
  rw [pop_frames]
  have inside : stack.height-1<stack.frames.length :=by rw [frames_length];omega
  have split:=List.take_append_getElem inside
  have atTop : stack.frames[stack.height-1]=
      ((stack.topNode positive).val.val,(stack.topLink positive).val) :=by
    simp only [frames,List.getElem_ofFn,topNode_val,topLink_val]
  rw [atTop] at split
  have complete : stack.height-1+1=stack.frames.length :=by rw [frames_length];omega
  rw [complete,List.take_length] at split
  exact split.symm

theorem reverse_top (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    stack.frames.reverse=((stack.topNode positive).val.val,(stack.topLink positive).val)::
      (stack.pop positive).val.frames.reverse :=by
  have split:=congrArg List.reverse (stack.top_decompose positive)
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] using split

end SSSP.Primitives.RetainedTraversalStack
