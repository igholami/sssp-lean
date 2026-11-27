import SSSP.Primitives.RetainedEulerZipper

/-! Erased tree-path and remaining-children invariants for DFS frames. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedEulerZipper
variable {n : ℕ}

def ValidFrame (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (level : ℕ) (frame : ℕ×ℕ) : Prop :=
  ∃inside : frame.1<n,forest.depth ⟨frame.1,inside⟩=level ∧
    (chain frame.2).IsSuffix (children forest ⟨frame.1,inside⟩)

def ValidFrames (forest : RootedForest n) (chain : ℕ→List (Fin n)) : List (ℕ×ℕ)→Prop
  | []=>True
  | frame::rest=>ValidFrames forest chain rest ∧ ValidFrame forest chain rest.length frame

theorem child_depth (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (node pointer next level : ℕ) (child : Fin n)
    (valid : ValidFrame forest chain level (node,pointer))
    (tail : chain pointer=child::chain next) : forest.depth child=level+1 :=by
  obtain ⟨inside,depth,suffix⟩:=valid
  have member : child∈children forest ⟨node,inside⟩ :=by
    apply suffix.subset
    rw [tail]
    exact List.mem_cons_self
  rw [forest.depth_parent child ⟨node,inside⟩ ((mem_children_iff forest _ _).mp member),depth]

theorem push_room (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (node pointer next : ℕ) (child : Fin n) (rest : List (ℕ×ℕ))
    (valid : ValidFrames forest chain ((node,pointer)::rest))
    (tail : chain pointer=child::chain next) : rest.length+1<n :=by
  have depth:=child_depth forest chain node pointer next rest.length child valid.2 tail
  have bounded:=forest.depth_lt child
  omega

theorem push_valid (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (node pointer next head : ℕ) (child : Fin n) (rest : List (ℕ×ℕ))
    (valid : ValidFrames forest chain ((node,pointer)::rest))
    (tail : chain pointer=child::chain next) (correct : chain head=children forest child) :
    ValidFrames forest chain ((child.val,head)::(node,next)::rest) :=by
  obtain ⟨inside,depth,suffix⟩:=valid.2
  have nextSuffix : (chain next).IsSuffix (chain pointer) :=by
    rw [tail]
    exact ⟨[child],rfl⟩
  have childDepth:=child_depth forest chain node pointer next rest.length child valid.2 tail
  refine ⟨⟨valid.1,inside,depth,nextSuffix.trans suffix⟩,child.isLt,?_,?_⟩
  · simpa only [List.length_cons] using childDepth
  · rw [correct]

theorem pop_valid (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (frame : ℕ×ℕ) (rest : List (ℕ×ℕ))
    (valid : ValidFrames forest chain (frame::rest)) : ValidFrames forest chain rest :=valid.1

theorem initial_valid (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (root : Fin n) (head : ℕ) (depth : forest.depth root=0)
    (correct : chain head=children forest root) : ValidFrames forest chain [(root.val,head)] :=by
  refine ⟨True.intro,root.isLt,depth,?_⟩
  rw [correct]
end SSSP.Primitives.RetainedEulerZipper
