import SSSP.Primitives.TreeQueriesCore
import SSSP.External.ForestTreeQueries
import SSSP.Primitives.FoldProperties

/-! Construct a depth-first Euler tour from retained child adjacency lists.
The recursive traversal returns its stored list; semantic tours are used only
in its correctness theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure OrderedTreeInput {n:ℕ} (F:RootedForest n) where
  childArray : Fin n→List (Fin n)
  childArray_eq : ∀v,childArray v=children F v

private theorem parentChildRecords {n:ℕ} (parent:Fin n→Option (Fin n))
    (vertices:List (Fin n)) (p:Fin n) :
    (((vertices.filterMap fun v=>(parent v).map fun q=>(q,v)).filter
      fun edge=>decide (edge.1=p)).map Prod.snd)=vertices.filter (fun v=>decide (parent v=some p)) := by
  induction vertices with
  | nil=>rfl
  | cons v rest ih=>
    cases hp:parent v with
    | none=>simp [hp,ih]
    | some q=>by_cases h:q=p <;> simp [hp,h,ih]

/-- Build children in original vertex order from the parent array. This stage
uses no static-query existence assumption. -/
noncomputable def buildOrderedTreeInput {n:ℕ} (F:RootedForest n) : Comp (OrderedTreeInput F) := by
  let prepared:=SSSP.External.buildStaticTreeInput F
  have he:∀v,prepared.val.children v=children F v := by
    intro v
    change (buildDirectedAdjacency Prod.fst Prod.snd
      (collectParentArcs F.parent (List.finRange n)).val).val v=children F v
    rw [buildDirectedAdjacency_val,collectParentArcs_val,parentChildRecords]
    rfl
  exact {val:=⟨prepared.val.children,he⟩,trace:=prepared.trace}

theorem buildOrderedTreeInput_cost {n:ℕ} (F:RootedForest n) :
    (buildOrderedTreeInput F).cost≤7*n := SSSP.External.buildStaticTreeInput_cost F

def reverseStoredWordListAux {α:Type} : List α→List α→Comp (List α)
  | [],out=>Comp.pure out
  | item::rest,out=>Comp.bind (Comp.emit .arrayRead item) fun item=>
      Comp.bind (Comp.emit .arrayWrite (item::out)) fun next=>reverseStoredWordListAux rest next

@[simp] theorem reverseStoredWordListAux_val {α:Type} (items out:List α) :
    (reverseStoredWordListAux items out).val=items.reverse++out := by
  induction items generalizing out with
  | nil=>rfl
  | cons item rest ih=>simp [reverseStoredWordListAux,Comp.bind_val',Comp.emit_val,ih,List.append_assoc]

@[simp] theorem reverseStoredWordListAux_cost {α:Type} (items out:List α) :
    (reverseStoredWordListAux items out).cost=2*items.length := by
  induction items generalizing out with
  | nil=>rfl
  | cons item rest ih=>simp [reverseStoredWordListAux,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih];omega

def reverseStoredWordList {α:Type} (items:List α) : Comp (List α) := reverseStoredWordListAux items []

@[simp] theorem reverseStoredWordList_val {α:Type} (items:List α) :
    (reverseStoredWordList items).val=items.reverse := by simp [reverseStoredWordList]

@[simp] theorem reverseStoredWordList_cost {α:Type} (items:List α) :
    (reverseStoredWordList items).cost=2*items.length := reverseStoredWordListAux_cost _ _

private theorem foldlM_append_val {α β:Type} (step:β→α→Comp β)
    (start:β) (left right:List α) :
    (Comp.foldlM step start (left++right)).val=
      (Comp.foldlM step (Comp.foldlM step start left).val right).val := by
  induction left generalizing start with
  | nil=>simp only [List.nil_append,Fold.nil_val]
  | cons item rest ih=>simpa only [List.cons_append,Fold.cons_val] using ih (step start item).val

private theorem foldlM_reverse_prefix {α β:Type} (step:List β→α→Comp (List β))
    (piece:α→List β) (items:List α)
    (hs:∀item∈items,∀out,(step out item).val=piece item++out) (out:List β) :
    (Comp.foldlM step out items.reverse).val=items.flatMap piece++out := by
  induction items generalizing out with
  | nil=>simp only [List.reverse_nil,Fold.nil_val,List.flatMap_nil,List.nil_append]
  | cons item rest ih=>
    rw [List.reverse_cons,foldlM_append_val]
    simp only [Fold.cons_val,Fold.nil_val]
    rw [hs item (List.mem_cons_self ..)]
    rw [ih (fun c hc=>hs c (List.mem_cons_of_mem item hc))]
    simp only [List.flatMap_cons,List.append_assoc]

/-- Fuel is the remaining depth bound. Every recorded vertex comes from the
retained child array; each traversal endpoint is explicitly stored. -/
noncomputable def storedEulerDfs {n:ℕ} (F:RootedForest n) (input:OrderedTreeInput F) :
    ℕ→Fin n→List (Fin n)→Comp (List (Fin n))
  | 0,_,tail=>Comp.pure tail
  | fuel+1,v,tail=>
    Comp.bind (Comp.emit .arrayRead (input.childArray v)) fun childList=>
    Comp.bind (reverseStoredWordList childList) fun reversed=>
    Comp.bind (Comp.foldlM (fun out child=>
      Comp.bind (Comp.emit .arrayWrite (v::out)) fun before=>storedEulerDfs F input fuel child before)
      tail reversed) fun tour=>Comp.emit .arrayWrite (v::tour)

theorem storedEulerDfs_val {n:ℕ} (F:RootedForest n) (input:OrderedTreeInput F)
    (fuel:ℕ) (v:Fin n) (tail:List (Fin n)) (hf:n-F.depth v≤fuel) :
    (storedEulerDfs F input fuel v tail).val=eulerSubtree F v++tail := by
  induction fuel generalizing v tail with
  | zero=>have hh:=F.depth_lt v;omega
  | succ fuel ih=>
    simp only [storedEulerDfs,Comp.bind_val',Comp.emit_val,reverseStoredWordList_val]
    rw [foldlM_reverse_prefix _ (fun child=>eulerSubtree F child++[v]) (input.childArray v)]
    · rw [input.childArray_eq,eulerSubtree_eq]
      simp only [List.cons_append]
    · intro child hc out
      have hp:F.parent child=some v :=
        (mem_children_iff F v child).mp ((input.childArray_eq v) ▸ hc)
      have hd:=F.depth_parent child v hp
      have hlt:=F.depth_lt child
      simp only [Comp.bind_val',Comp.emit_val]
      rw [ih child (v::out) (by omega)]
      simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem foldlM_cost_with_credit {α β:Type} (step:β→α→Comp β)
    (items:List α) (credit:ℕ) (weight:α→ℕ)
    (hs:∀item∈items,∀out,(step out item).cost+credit+5≤weight item) (out:β) :
    (Comp.foldlM step out items).cost+credit*items.length≤(items.map weight).sum+1 := by
  induction items generalizing out with
  | nil=>simp [Comp.foldlM,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost]
  | cons item rest ih=>
    have hh:=hs item (List.mem_cons_self ..) out
    have hr:=ih (fun c hc=>hs c (List.mem_cons_of_mem item hc)) (step out item).val
    rw [Comp.foldlM]
    simp only [Comp.bind_cost',Comp.emit_bindProduced_cost,Comp.emit_cost,Comp.emit_val,
      List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- The complete Euler traversal costs linear work in its subtree size. -/
theorem storedEulerDfs_cost {n:ℕ} (F:RootedForest n) (input:OrderedTreeInput F)
    (fuel:ℕ) (v:Fin n) (tail:List (Fin n)) (hf:n-F.depth v≤fuel) :
    (storedEulerDfs F input fuel v tail).cost+8≤11*subtreeSize F v := by
  induction fuel generalizing v tail with
  | zero=>have hh:=F.depth_lt v;omega
  | succ fuel ih=>
    let step:=fun out child=>
      Comp.bind (Comp.emit .arrayWrite (v::out)) fun before=>storedEulerDfs F input fuel child before
    have hs:∀child∈(input.childArray v).reverse,∀out,(step out child).cost+2+5≤11*subtreeSize F child := by
      intro child hc out
      have hm:child∈children F v := by
        rw [← input.childArray_eq]
        exact List.mem_reverse.mp hc
      have hp:=(mem_children_iff F v child).mp hm
      have hd:=F.depth_parent child v hp
      have hlt:=F.depth_lt child
      have hh:=ih child (v::out) (by omega)
      simp only [step,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      omega
    have hfold:=foldlM_cost_with_credit step (input.childArray v).reverse 2
      (fun child=>11*subtreeSize F child) hs tail
    have hsum:(((input.childArray v).reverse).map (fun child=>11*subtreeSize F child)).sum=
        11*((children F v).map (subtreeSize F)).sum := by
      rw [List.map_reverse,List.sum_reverse,input.childArray_eq]
      induction children F v with
      | nil=>simp
      | cons c cs ih=>simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
    rw [hsum,List.length_reverse] at hfold
    unfold storedEulerDfs
    simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,
      reverseStoredWordList_cost,reverseStoredWordList_val]
    change 1+(2*(input.childArray v).length+
      ((Comp.foldlM step tail (input.childArray v).reverse).cost+1))+8≤11*subtreeSize F v
    rw [subtreeSize_eq]
    omega

/-- Return the stored Euler tour of an augmented forest, including all roots. -/
noncomputable def buildStoredEulerTour {k:ℕ} (F:RootedForest k) :
    Comp (List (Fin (k+1))) :=
  Comp.bind (buildOrderedTreeInput F.augment) fun input=>
    storedEulerDfs F.augment input (k+1) (Fin.last k) []

theorem buildStoredEulerTour_val {k:ℕ} (F:RootedForest k) :
    (buildStoredEulerTour F).val=eulerSubtree F.augment (Fin.last k) := by
  simp only [buildStoredEulerTour,Comp.bind_val']
  simpa only [List.append_nil] using storedEulerDfs_val F.augment
    (buildOrderedTreeInput F.augment).val (k+1) (Fin.last k) [] (by omega)

theorem buildStoredEulerTour_cost {k:ℕ} (F:RootedForest k) :
    (buildStoredEulerTour F).cost≤18*(k+1) := by
  have hi:=buildOrderedTreeInput_cost F.augment
  have hd:=storedEulerDfs_cost F.augment (buildOrderedTreeInput F.augment).val
    (k+1) (Fin.last k) [] (by omega)
  rw [subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last] at hd
  simp only [buildStoredEulerTour,Comp.bind_cost']
  omega


/-- Copy the returned traversal list into an indexed array. -/
def copyWordListToArray {α:Type} : List α→Array α→Comp (Array α)
  | [],out=>Comp.pure out
  | item::rest,out=>Comp.bind (Comp.emit .arrayRead item) fun item=>
      Comp.bind (Comp.emit .arrayWrite (out.push item)) fun next=>copyWordListToArray rest next

theorem copyWordListToArray_val {α:Type} (items:List α) (out:Array α) :
    (copyWordListToArray items out).val.toList=out.toList++items := by
  induction items generalizing out with
  | nil=>simp [copyWordListToArray]
  | cons item rest ih=>simp [copyWordListToArray,Comp.bind_val',Comp.emit_val,ih,List.append_assoc]

@[simp] theorem copyWordListToArray_cost {α:Type} (items:List α) (out:Array α) :
    (copyWordListToArray items out).cost=2*items.length := by
  induction items generalizing out with
  | nil=>rfl
  | cons item rest ih=>simp [copyWordListToArray,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih];omega

noncomputable def buildStoredEulerArray {k:ℕ} (F:RootedForest k) :
    Comp {tour:Array (Fin (k+1)) // tour.toList=eulerSubtree F.augment (Fin.last k)} := by
  let walk:=buildStoredEulerTour F
  let array:=copyWordListToArray walk.val #[]
  have he:array.val.toList=eulerSubtree F.augment (Fin.last k) := by
    rw [copyWordListToArray_val]
    simpa only [Array.toList_empty,List.nil_append] using buildStoredEulerTour_val F
  exact {val:=⟨array.val,he⟩,trace:=walk.trace++array.trace}

theorem buildStoredEulerArray_cost {k:ℕ} (F:RootedForest k) :
    (buildStoredEulerArray F).cost≤22*(k+1) := by
  have ht:=buildStoredEulerTour_cost F
  have hc:=copyWordListToArray_cost (buildStoredEulerTour F).val (#[]:Array (Fin (k+1)))
  have hl:(buildStoredEulerTour F).val.length=2*(k+1)-1 := by
    rw [buildStoredEulerTour_val,eulerSubtree_length,
      subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last]
  unfold buildStoredEulerArray
  simp only [Comp.cost,List.length_append]
  change (buildStoredEulerTour F).cost+(copyWordListToArray (buildStoredEulerTour F).val #[]).cost≤_
  rw [hl] at hc
  omega

end SSSP.Primitives
