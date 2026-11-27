import SSSP.Primitives.TreeQueriesCore

/-! Erased remaining-tour invariant for explicit DFS stack frames. The runtime
traversal never constructs these lists; it reads head/link columns and appends
one returned vertex word at each output step. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RetainedEulerZipper
variable {n : ℕ}

def pending (forest : RootedForest n) (chain : ℕ→List (Fin n)) (frame : ℕ×ℕ) : List ℕ :=
  (chain frame.2).flatMap fun child=>(eulerSubtree forest child).map Fin.val++[frame.1]

def future (forest : RootedForest n) (chain : ℕ→List (Fin n)) : List (ℕ×ℕ)→List ℕ
  | []=>[]
  | frame::rest=>pending forest chain frame++
      match rest with
      | []=>[]
      | parent::_=>parent.1::future forest chain rest

theorem child_tour (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (child : Fin n) (head : ℕ) (correct : chain head=children forest child) :
    (eulerSubtree forest child).map Fin.val=child.val::pending forest chain (child.val,head) :=by
  rw [eulerSubtree_eq]
  simp only [List.map_cons,List.map_flatMap,List.map_append,List.map_nil,pending,correct]

theorem push (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (node pointer next head : ℕ) (child : Fin n) (rest : List (ℕ×ℕ))
    (tail : chain pointer=child::chain next) (correct : chain head=children forest child) :
    future forest chain ((node,pointer)::rest)=
      child.val::future forest chain ((child.val,head)::(node,next)::rest) :=by
  have tour:=child_tour forest chain child head correct
  cases rest with
  | nil=>simp only [future,pending,tail,List.flatMap_cons,tour,List.cons_append,
      List.append_assoc,List.singleton_append,List.nil_append,List.append_nil]
  | cons parent rest=>simp only [future,pending,tail,List.flatMap_cons,tour,List.cons_append,
      List.append_assoc,List.singleton_append,List.nil_append,List.append_nil]

@[simp] theorem pop_last (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (node pointer : ℕ) (empty : chain pointer=[]) :
    future forest chain [(node,pointer)]=[] :=by
  simp only [future,pending,empty,List.flatMap_nil,List.nil_append]

@[simp] theorem pop_parent (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (node pointer : ℕ) (parent : ℕ×ℕ) (rest : List (ℕ×ℕ)) (empty : chain pointer=[]) :
    future forest chain ((node,pointer)::parent::rest)=parent.1::future forest chain (parent::rest) :=by
  simp only [future,pending,empty,List.flatMap_nil,List.nil_append]

/-- Termination potential, used only as the erased well-founded loop measure. -/
def measure (forest : RootedForest n) (chain : ℕ→List (Fin n)) (frames : List (ℕ×ℕ)) : ℕ :=
  2*(future forest chain frames).length+frames.length

theorem push_progress (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (node pointer next head : ℕ) (child : Fin n) (rest : List (ℕ×ℕ))
    (tail : chain pointer=child::chain next) (correct : chain head=children forest child) :
    measure forest chain ((child.val,head)::(node,next)::rest)<measure forest chain ((node,pointer)::rest) :=by
  simp only [measure,push forest chain node pointer next head child rest tail correct,List.length_cons]
  omega

theorem pop_progress (forest : RootedForest n) (chain : ℕ→List (Fin n))
    (node pointer : ℕ) (rest : List (ℕ×ℕ)) (empty : chain pointer=[]) :
    measure forest chain rest<measure forest chain ((node,pointer)::rest) :=by
  cases rest with
  | nil=>simp only [measure,pop_last forest chain node pointer empty,future,List.length_nil,List.length_cons];omega
  | cons parent rest=>
    simp only [measure,pop_parent forest chain node pointer parent rest empty,List.length_cons]
    omega
end RetainedEulerZipper
end SSSP.Primitives
