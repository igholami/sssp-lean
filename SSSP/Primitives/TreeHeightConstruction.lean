import SSSP.Primitives.TreeVertexPass

/-! Heights and first maximum-height children from a child-first array pass. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

abbrev HeightHeavy (n : ℕ) := ℕ × Option (Fin n)

def scanStoredChildHeights {n : ℕ} (table : Fin n → HeightHeavy n) : List (Fin n) → Comp ℕ
  | [] => Comp.emit .wordAdd 0
  | c::rest =>
    Comp.bind (scanStoredChildHeights table rest) fun previous =>
    Comp.bind (Comp.emit .arrayRead (table c).1) fun height =>
    Comp.bind (Comp.emit .wordAdd (height+1)) fun candidate =>
    Comp.bind (Comp.emit .wordCmp (decide (candidate≤previous))) fun lower =>
      Comp.pure (if lower then previous else candidate)

@[simp] theorem scanStoredChildHeights_val {n : ℕ} (table : Fin n → HeightHeavy n)
    (vertices : List (Fin n)) :
    (scanStoredChildHeights table vertices).val=
      (vertices.map (fun c => (table c).1+1)).foldr max 0 := by
  induction vertices with
  | nil => rfl
  | cons c rest ih =>
    simp only [scanStoredChildHeights,Comp.bind_val',Comp.emit_val,Comp.pure_val,ih,
      List.map_cons,List.foldr_cons,decide_eq_true_eq]
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (by omega)).symm

@[simp] theorem scanStoredChildHeights_cost {n : ℕ} (table : Fin n → HeightHeavy n)
    (vertices : List (Fin n)) : (scanStoredChildHeights table vertices).cost=1+3*vertices.length := by
  induction vertices with
  | nil => rfl
  | cons c rest ih =>
    simp only [scanStoredChildHeights,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost,
      Comp.emit_val,ih,List.length_cons]
    omega

def findStoredHeavyChild {n : ℕ} (table : Fin n → HeightHeavy n) (height : ℕ) :
    List (Fin n) → Comp (Option (Fin n))
  | [] => Comp.pure none
  | c::rest =>
    Comp.bind (Comp.emit .arrayRead (table c).1) fun childHeight =>
    Comp.bind (Comp.emit .wordAdd (childHeight+1)) fun candidate =>
    Comp.bind (Comp.emit .wordCmp (decide (candidate=height))) fun equal =>
      if equal then Comp.pure (some c) else findStoredHeavyChild table height rest

@[simp] theorem findStoredHeavyChild_val {n : ℕ} (table : Fin n → HeightHeavy n)
    (height : ℕ) (vertices : List (Fin n)) :
    (findStoredHeavyChild table height vertices).val=
      vertices.find? (fun c => decide ((table c).1+1=height)) := by
  induction vertices with
  | nil => rfl
  | cons c rest ih =>
    simp only [findStoredHeavyChild,Comp.bind_val',Comp.emit_val,List.find?_cons]
    split_ifs <;> simp_all only [Comp.pure_val]

theorem findStoredHeavyChild_cost {n : ℕ} (table : Fin n → HeightHeavy n)
    (height : ℕ) (vertices : List (Fin n)) :
    (findStoredHeavyChild table height vertices).cost≤3*vertices.length := by
  induction vertices with
  | nil => rfl
  | cons c rest ih =>
    simp only [findStoredHeavyChild,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    by_cases h : (table c).1+1=height
    · simp [h,Comp.pure_cost]
    · simp [h]
      omega

def storedHeightStep {n : ℕ} (input : Fin n → List (Fin n))
    (v : Fin n) (table : Fin n → HeightHeavy n) : Comp (Fin n → HeightHeavy n) :=
  Comp.bind (Comp.emit .arrayRead (input v)) fun children =>
  Comp.bind (scanStoredChildHeights table children) fun height =>
  Comp.bind (findStoredHeavyChild table height children) fun child =>
    Comp.emitN .arrayWrite 2 (Function.update table v (height,child))

@[simp] theorem storedHeightStep_val {n : ℕ} (input : Fin n → List (Fin n))
    (v : Fin n) (table : Fin n → HeightHeavy n) :
    (storedHeightStep input v table).val=Function.update table v
      (let h := ((input v).map (fun c => (table c).1+1)).foldr max 0
       (h,(input v).find? (fun c => decide ((table c).1+1=h)))) := by
  simp [storedHeightStep,Comp.bind_val',Comp.emit_val,Comp.emitN_val]

theorem storedHeightStep_cost {n : ℕ} (input : Fin n → List (Fin n))
    (v : Fin n) (table : Fin n → HeightHeavy n) :
    (storedHeightStep input v table).cost≤4+6*(input v).length := by
  have hf := findStoredHeavyChild_cost table (scanStoredChildHeights table (input v)).val (input v)
  simp only [storedHeightStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
    scanStoredChildHeights_cost,Comp.emitN_cost]
  omega

noncomputable def buildStoredHeights {n : ℕ} (F : RootedForest n) :
    Comp {table : Fin n → HeightHeavy n //
      ∀ v,table v=(treeHeight F v,heavyChild F v)} := by
  let input := buildOrderedTreeInput F
  let order := buildTreeParentOrder F
  let reversed := reverseStoredWordList order.val.vertices
  let run := runVertexPass (storedHeightStep input.val.childArray) reversed.val (fun _ => (0,none))
  let target := fun v => (treeHeight F v,heavyChild F v)
  have hc : ∀ v table,(∀ d,F.parent d=some v → table d=target d) →
      (storedHeightStep input.val.childArray v table).val v=target v := by
    intro v table htable
    dsimp only [target] at htable ⊢
    rw [storedHeightStep_val,Function.update_self]
    have he : ∀ c∈input.val.childArray v,(table c).1=treeHeight F c := by
      intro c hm
      have hp := (mem_children_iff F v c).mp ((input.val.childArray_eq v) ▸ hm)
      exact congrArg Prod.fst (htable c hp)
    have hh : ((input.val.childArray v).map (fun c => (table c).1+1)).foldr max 0=treeHeight F v := by
      rw [treeHeight_eq,← input.val.childArray_eq]
      congr 1
      exact List.map_congr_left (fun c hm => by rw [he c hm])
    rw [hh]
    dsimp only
    congr 1
    unfold heavyChild
    rw [← input.val.childArray_eq]
    apply List.find?_congr
    intro c hm
    rw [he c hm]
  have he := runVertexPass_correct (storedHeightStep input.val.childArray)
    (fun d v => F.parent d=some v) target hc
    (by intro v table z hz;rw [storedHeightStep_val,Function.update_of_ne hz])
    (fun v => n-order.val.vertices.idxOf v)
    (by
      intro d v hp
      have hh:=order.val.before d v hp
      have hb:=parentOrder_idx_bound order.val d
      omega) reversed.val (by rw [reverseStoredWordList_val];exact childOrder_sorted order.val)
    (fun _ => (0,none)) (by
      intro v hv
      exact False.elim (hv (by
        rw [reverseStoredWordList_val,List.mem_reverse]
        exact order.val.perm.mem_iff.mpr (List.mem_finRange v))))
  exact {
    val := ⟨run.val,fun v => congrFun he v⟩
    trace := input.trace++order.trace++reversed.trace++run.trace }

theorem buildStoredHeights_cost {n : ℕ} (F : RootedForest n) :
    (buildStoredHeights F).cost ≤ 40*n+1 := by
  let input := buildOrderedTreeInput F
  let order := buildTreeParentOrder F
  have hi := buildOrderedTreeInput_cost F
  have ho := buildTreeParentOrder_cost F
  have hlen := parentOrder_length order.val
  have hs := parentOrder_childLengthSum_le F input.val order.val
  have hr := runVertexPass_cost (storedHeightStep input.val.childArray)
    (fun v => 4+6*(input.val.childArray v).length)
    (storedHeightStep_cost input.val.childArray) order.val.vertices.reverse (fun _ => (0,none))
  have hsum : ∀ vertices : List (Fin n),
      (vertices.map (fun v => 4+6*(input.val.childArray v).length)).sum=
      4*vertices.length+6*(vertices.map (fun v => (input.val.childArray v).length)).sum := by
    intro vertices
    induction vertices with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      omega
  rw [hsum,List.length_reverse,List.map_reverse,List.sum_reverse,hlen] at hr
  unfold buildStoredHeights
  simp only [Comp.cost,List.length_append]
  change input.cost+order.cost+(reverseStoredWordList order.val.vertices).cost+
    (runVertexPass (storedHeightStep input.val.childArray)
      (reverseStoredWordList order.val.vertices).val (fun _ => (0,none))).cost ≤ _
  rw [reverseStoredWordList_cost,reverseStoredWordList_val,hlen]
  change input.cost≤7*n at hi
  change order.cost≤21*n+1 at ho
  omega

end SSSP.Primitives
