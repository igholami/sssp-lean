import SSSP.Primitives.TreeVertexPass
import SSSP.Primitives.FoldProperties

/-! Traverse cached unmarked child lists, producing actual preorder and shape bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure StoredUnmarkedInput {k : ℕ} (F : RootedForest k) (B : ℕ) where
  childArray : Fin (k+1) → List (Fin (k+1))
  childArray_eq : ∀ v,childArray v=unmarkedChildren F B v

def filterStoredUnmarked {n : ℕ} (marked : Fin n → Bool) : List (Fin n) → Comp (List (Fin n))
  | [] => Comp.pure []
  | v::rest =>
    Comp.bind (Comp.emit .arrayRead (marked v)) fun flag =>
    Comp.bind (Comp.emit .wordBit (!flag)) fun keep =>
    Comp.bind (filterStoredUnmarked marked rest) fun tail =>
      if keep then Comp.emit .arrayWrite (v::tail) else Comp.pure tail

@[simp] theorem filterStoredUnmarked_val {n : ℕ} (marked : Fin n → Bool) (vertices : List (Fin n)) :
    (filterStoredUnmarked marked vertices).val=vertices.filter (fun v => !marked v) := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    cases h : marked v <;> simp [filterStoredUnmarked,Comp.bind_val',Comp.emit_val,h,ih]

theorem filterStoredUnmarked_cost {n : ℕ} (marked : Fin n → Bool) (vertices : List (Fin n)) :
    (filterStoredUnmarked marked vertices).cost≤3*vertices.length := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    cases h : marked v <;>
      simp only [filterStoredUnmarked,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,h,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,Comp.pure_cost,List.length_cons] <;> omega

def storeUnmarkedChildren {n : ℕ} (input : Fin n → List (Fin n)) (marked : Fin n → Bool) :
    List (Fin n) → (Fin n → List (Fin n)) → Comp (Fin n → List (Fin n))
  | [],out => Comp.pure out
  | v::rest,out =>
    Comp.bind (Comp.emit .arrayRead (input v)) fun children =>
    Comp.bind (filterStoredUnmarked marked children) fun selected =>
    Comp.bind (Comp.emit .arrayWrite (Function.update out v selected)) fun updated =>
      storeUnmarkedChildren input marked rest updated

theorem storeUnmarkedChildren_val {n : ℕ} (input : Fin n → List (Fin n)) (marked : Fin n → Bool)
    (vertices : List (Fin n)) (out : Fin n → List (Fin n)) (v : Fin n) :
    (storeUnmarkedChildren input marked vertices out).val v=
      if v∈vertices then (input v).filter (fun c => !marked c) else out v := by
  induction vertices generalizing out with
  | nil => simp [storeUnmarkedChildren]
  | cons w rest ih =>
    simp only [storeUnmarkedChildren,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : v∈rest
    · simp [hm]
    · by_cases he : v=w
      · subst w;simp [hm]
      · simp [hm,he]

theorem storeUnmarkedChildren_cost {n : ℕ} (input : Fin n → List (Fin n)) (marked : Fin n → Bool)
    (vertices : List (Fin n)) (out : Fin n → List (Fin n)) :
    (storeUnmarkedChildren input marked vertices out).cost≤2*vertices.length+
      3*(vertices.map (fun v => (input v).length)).sum := by
  induction vertices generalizing out with
  | nil => rfl
  | cons v rest ih =>
    have hf := filterStoredUnmarked_cost marked (input v)
    have hi := ih (Function.update out v (filterStoredUnmarked marked (input v)).val)
    simp only [storeUnmarkedChildren,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      List.length_cons,List.map_cons,List.sum_cons]
    omega

noncomputable def buildStoredUnmarkedInput {k : ℕ} (F : RootedForest k) (B : ℕ)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v}) :
    Comp (StoredUnmarkedInput F B) := by
  let input := buildOrderedTreeInput F.augment
  let run := storeUnmarkedChildren input.val.childArray marked.val (List.finRange (k+1)) (fun _ => [])
  have hr : ∀ v,run.val v=unmarkedChildren F B v := by
    intro v
    simp only [run,storeUnmarkedChildren_val,List.mem_finRange,ite_true,
      input.val.childArray_eq,marked.property]
    rfl
  exact {val := ⟨run.val,hr⟩,trace := input.trace++run.trace}

private theorem foldlM_append_value {α β : Type} (step : β → α → Comp β)
    (start : β) (left right : List α) :
    (Comp.foldlM step start (left++right)).val=
      (Comp.foldlM step (Comp.foldlM step start left).val right).val := by
  induction left generalizing start with
  | nil =>simp only [List.nil_append,Fold.nil_val]
  | cons x rest ih => simpa only [Fold.cons_val,List.cons_append] using ih (step start x).val

private theorem foldlM_reverse_prefix_value {α β : Type} (step : List β → α → Comp (List β))
    (piece : α → List β) (vertices : List α)
    (hs : ∀ v∈vertices,∀ out,(step out v).val=piece v++out) (out : List β) :
    (Comp.foldlM step out vertices.reverse).val=vertices.flatMap piece++out := by
  induction vertices generalizing out with
  | nil =>simp only [List.reverse_nil,Fold.nil_val,List.flatMap_nil,List.nil_append]
  | cons v rest ih =>
    rw [List.reverse_cons,foldlM_append_value]
    simp only [Fold.cons_val,Fold.nil_val]
    rw [hs v (List.mem_cons_self ..),ih (fun c hc => hs c (List.mem_cons_of_mem v hc))]
    simp only [List.flatMap_cons,List.append_assoc]

private theorem foldlM_cost_credit {α β : Type} (step : β → α → Comp β)
    (vertices : List α) (credit : ℕ) (weight : α → ℕ)
    (hs : ∀ v∈vertices,∀ out,(step out v).cost+credit+5≤weight v) (out : β) :
    (Comp.foldlM step out vertices).cost+credit*vertices.length≤(vertices.map weight).sum+1 := by
  induction vertices generalizing out with
  | nil => simp [Comp.foldlM,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost]
  | cons v rest ih =>
    have hv := hs v (List.mem_cons_self ..) out
    have hr := ih (fun c hc => hs c (List.mem_cons_of_mem v hc)) (step out v).val
    rw [Comp.foldlM]
    simp only [Comp.bind_cost',Comp.emit_bindProduced_cost,Comp.emit_val,Comp.emit_cost,
      List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

noncomputable def storedUnmarkedPreorder {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B) : ℕ → Fin (k+1) → List (Fin (k+1)) → Comp (List (Fin (k+1)))
  | 0,_,tail => Comp.pure tail
  | fuel+1,v,tail =>
    Comp.bind (Comp.emit .arrayRead (input.childArray v)) fun children =>
    Comp.bind (reverseStoredWordList children) fun reversed =>
    Comp.bind (Comp.foldlM (fun out child => storedUnmarkedPreorder F B input fuel child out) tail reversed)
      fun out => Comp.emit .arrayWrite (v::out)

noncomputable def storedUnmarkedShapeBits {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B) : ℕ → Fin (k+1) → List Bool → Comp (List Bool)
  | 0,_,tail => Comp.pure tail
  | fuel+1,v,tail =>
    Comp.bind (Comp.emit .arrayRead (input.childArray v)) fun children =>
    Comp.bind (reverseStoredWordList children) fun reversed =>
    Comp.bind (Comp.emit .arrayWrite (false::tail)) fun after =>
    Comp.bind (Comp.foldlM (fun out child => storedUnmarkedShapeBits F B input fuel child out) after reversed)
      fun out => Comp.emit .arrayWrite (true::out)

theorem storedUnmarkedPreorder_val {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B) (fuel : ℕ) (v : Fin (k+1)) (tail : List (Fin (k+1)))
    (hf : (k+1)-F.augment.depth v≤fuel) :
    (storedUnmarkedPreorder F B input fuel v tail).val=unmarkedPreorder F B v++tail := by
  induction fuel generalizing v tail with
  | zero => have h:=F.augment.depth_lt v;omega
  | succ fuel ih =>
    simp only [storedUnmarkedPreorder,Comp.bind_val',Comp.emit_val,reverseStoredWordList_val]
    rw [foldlM_reverse_prefix_value _ (unmarkedPreorder F B) (input.childArray v)]
    · rw [input.childArray_eq,unmarkedPreorder_eq]
      rfl
    · intro child hc out
      have hm := (mem_unmarkedChildren_iff F B v child).mp ((input.childArray_eq v) ▸ hc)
      have hd:=F.augment.depth_parent child v hm.1
      have hl:=F.augment.depth_lt child
      exact ih child out (by omega)

theorem storedUnmarkedShapeBits_val {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B) (fuel : ℕ) (v : Fin (k+1)) (tail : List Bool)
    (hf : (k+1)-F.augment.depth v≤fuel) :
    (storedUnmarkedShapeBits F B input fuel v tail).val=unmarkedShapeBits F B v++tail := by
  induction fuel generalizing v tail with
  | zero => have h:=F.augment.depth_lt v;omega
  | succ fuel ih =>
    simp only [storedUnmarkedShapeBits,Comp.bind_val',Comp.emit_val,reverseStoredWordList_val]
    rw [foldlM_reverse_prefix_value _ (unmarkedShapeBits F B) (input.childArray v)]
    · rw [input.childArray_eq,unmarkedShapeBits_eq]
      simp only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append]
    · intro child hc out
      have hm := (mem_unmarkedChildren_iff F B v child).mp ((input.childArray_eq v) ▸ hc)
      have hd:=F.augment.depth_parent child v hm.1
      have hl:=F.augment.depth_lt child
      exact ih child out (by omega)

theorem buildStoredUnmarkedInput_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v}) :
    (buildStoredUnmarkedInput F B marked).cost≤12*(k+1) := by
  let input := buildOrderedTreeInput F.augment
  have hi := buildOrderedTreeInput_cost F.augment
  have hr := storeUnmarkedChildren_cost input.val.childArray marked.val (List.finRange (k+1)) (fun _ => [])
  have hs : ((List.finRange (k+1)).map (fun v => (input.val.childArray v).length)).sum≤k+1 := by
    rw [sumVertexWeights_eq_finite_sum _ (List.nodup_finRange _)]
    have hall : (List.finRange (k+1)).toFinset=Finset.univ := by ext v;simp
    rw [hall]
    exact treeChildLengthSum_le F.augment input.val
  simp only [List.length_finRange] at hr
  unfold buildStoredUnmarkedInput
  simp only [Comp.cost,List.length_append]
  change input.cost+(storeUnmarkedChildren input.val.childArray marked.val
    (List.finRange (k+1)) (fun _ => [])).cost≤_
  change input.cost≤7*(k+1) at hi
  omega

theorem unmarkedPreorder_size_eq {k : ℕ} (F : RootedForest k) (B : ℕ) (v : Fin (k+1)) :
    (unmarkedPreorder F B v).length=1+
      ((unmarkedChildren F B v).map (fun c => (unmarkedPreorder F B c).length)).sum := by
  rw [unmarkedPreorder_eq,List.length_cons,List.length_flatMap]
  omega

private theorem sum_scaled_sizes {α : Type} (vertices : List α) (size : α → ℕ) (factor : ℕ) :
    (vertices.map (fun v => factor*size v)).sum=factor*(vertices.map size).sum := by
  induction vertices with
  | nil => simp
  | cons v rest ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem storedUnmarkedPreorder_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B) (fuel : ℕ) (v : Fin (k+1)) (tail : List (Fin (k+1)))
    (hf : (k+1)-F.augment.depth v≤fuel) :
    (storedUnmarkedPreorder F B input fuel v tail).cost+7≤10*(unmarkedPreorder F B v).length := by
  induction fuel generalizing v tail with
  | zero => have h:=F.augment.depth_lt v;omega
  | succ fuel ih =>
    let step := fun out child => storedUnmarkedPreorder F B input fuel child out
    have hs : ∀ child∈(input.childArray v).reverse,∀ out,(step out child).cost+2+5≤
        10*(unmarkedPreorder F B child).length := by
      intro child hc out
      have hm : child∈unmarkedChildren F B v := by
        rw [← input.childArray_eq]
        exact List.mem_reverse.mp hc
      have hp := (mem_unmarkedChildren_iff F B v child).mp hm
      have hd:=F.augment.depth_parent child v hp.1
      have hl:=F.augment.depth_lt child
      exact ih child out (by omega)
    have hh := foldlM_cost_credit step (input.childArray v).reverse 2
      (fun c => 10*(unmarkedPreorder F B c).length) hs tail
    rw [List.map_reverse,List.sum_reverse,input.childArray_eq,sum_scaled_sizes] at hh
    rw [List.length_reverse] at hh
    unfold storedUnmarkedPreorder
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,reverseStoredWordList_cost,
      reverseStoredWordList_val]
    change 1+(2*(input.childArray v).length+((Comp.foldlM step tail (input.childArray v).reverse).cost+1))+7≤_
    rw [input.childArray_eq,unmarkedPreorder_size_eq]
    omega

theorem storedUnmarkedShapeBits_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B) (fuel : ℕ) (v : Fin (k+1)) (tail : List Bool)
    (hf : (k+1)-F.augment.depth v≤fuel) :
    (storedUnmarkedShapeBits F B input fuel v tail).cost+7≤11*(unmarkedPreorder F B v).length := by
  induction fuel generalizing v tail with
  | zero => have h:=F.augment.depth_lt v;omega
  | succ fuel ih =>
    let step := fun out child => storedUnmarkedShapeBits F B input fuel child out
    have hs : ∀ child∈(input.childArray v).reverse,∀ out,(step out child).cost+2+5≤
        11*(unmarkedPreorder F B child).length := by
      intro child hc out
      have hm : child∈unmarkedChildren F B v := by
        rw [← input.childArray_eq]
        exact List.mem_reverse.mp hc
      have hp := (mem_unmarkedChildren_iff F B v child).mp hm
      have hd:=F.augment.depth_parent child v hp.1
      have hl:=F.augment.depth_lt child
      exact ih child out (by omega)
    have hh := foldlM_cost_credit step (input.childArray v).reverse 2
      (fun c => 11*(unmarkedPreorder F B c).length) hs (false::tail)
    rw [List.map_reverse,List.sum_reverse,input.childArray_eq,sum_scaled_sizes] at hh
    rw [List.length_reverse] at hh
    unfold storedUnmarkedShapeBits
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,reverseStoredWordList_cost,
      reverseStoredWordList_val]
    change 1+(2*(input.childArray v).length+(1+
      ((Comp.foldlM step (false::tail) (input.childArray v).reverse).cost+1)))+7≤_
    rw [input.childArray_eq,unmarkedPreorder_size_eq]
    omega

end SSSP.Primitives
