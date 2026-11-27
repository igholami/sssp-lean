import SSSP.Primitives.TreePathConstruction

/-! Construct extended ladders by parent-chain and heavy-child scans. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def parentStep {n : ℕ} (F : RootedForest n) (v : Fin n) : Fin n := (F.parent v).getD v

theorem parentStep_ancestorUp {n : ℕ} (F : RootedForest n) (v : Fin n) (steps : ℕ) :
    F.ancestorUp (parentStep F v) steps=F.ancestorUp v (steps+1) := by
  cases hp : F.parent v with
  | none => simp [parentStep,hp,F.ancestorUp_root hp,RootedForest.ancestorUp]
  | some p => simp [parentStep,hp,RootedForest.ancestorUp]

def upChainList {n : ℕ} (F : RootedForest n) : ℕ → Fin n → List (Fin n)
  | 0,_ => []
  | steps+1,v => upChainList F steps (parentStep F v)++[parentStep F v]

@[simp] theorem upChainList_length {n : ℕ} (F : RootedForest n) (steps : ℕ) (v : Fin n) :
    (upChainList F steps v).length=steps := by
  induction steps generalizing v with
  | zero => rfl
  | succ steps ih => simp [upChainList,ih]

theorem upChainList_get {n : ℕ} (F : RootedForest n) (steps : ℕ) (v : Fin n)
    (i : ℕ) (hi : i<steps) :
    (upChainList F steps v)[i]'(by rw [upChainList_length];exact hi)=F.ancestorUp v (steps-i) := by
  induction steps generalizing v i with
  | zero => omega
  | succ steps ih =>
    by_cases h : i<steps
    · have hi' : i<(upChainList F steps (parentStep F v)).length := by
        rw [upChainList_length];exact h
      simp only [upChainList,List.getElem_append_left hi']
      rw [ih (parentStep F v) i h,parentStep_ancestorUp]
      congr 1
      omega
    · have he : i=steps := by omega
      subst i
      cases hp : F.parent v <;>
        simp [upChainList,List.getElem_append_right,RootedForest.ancestorUp,parentStep,hp]

def buildStoredUpChain {n : ℕ} (F : RootedForest n) :
    ℕ → Fin n → List (Fin n) → Comp (List (Fin n))
  | 0,_,out => Comp.pure out
  | steps+1,v,out =>
    let parent := Comp.emit .arrayRead (F.parent v)
    let decoded := Comp.emit .branch parent.val
    let remaining := Comp.emit .wordSub steps
    let next := Comp.emit .arrayWrite (decoded.val.getD v::out)
    let tail := buildStoredUpChain F remaining.val (decoded.val.getD v) next.val
    {val := tail.val,trace := parent.trace++decoded.trace++remaining.trace++next.trace++tail.trace}

@[simp] theorem buildStoredUpChain_val {n : ℕ} (F : RootedForest n)
    (steps : ℕ) (v : Fin n) (out : List (Fin n)) :
    (buildStoredUpChain F steps v out).val=upChainList F steps v++out := by
  induction steps generalizing v out with
  | zero => rfl
  | succ steps ih =>
    simp [buildStoredUpChain,Comp.bind_val',Comp.emit_val,ih,upChainList,parentStep,List.append_assoc]

@[simp] theorem buildStoredUpChain_cost {n : ℕ} (F : RootedForest n)
    (steps : ℕ) (v : Fin n) (out : List (Fin n)) :
    (buildStoredUpChain F steps v out).cost=4*steps := by
  induction steps generalizing v out with
  | zero => rfl
  | succ steps ih =>
    unfold buildStoredUpChain
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    change 1+1+1+1+(buildStoredUpChain F steps _ _).cost=_
    rw [ih]
    omega

def downChainList {n : ℕ} (heavy : Fin n → Option (Fin n)) : ℕ → Fin n → List (Fin n)
  | 0,_ => []
  | steps+1,v => v::downChainList heavy steps ((heavy v).getD v)

@[simp] theorem downChainList_length {n : ℕ} (heavy : Fin n → Option (Fin n))
    (steps : ℕ) (v : Fin n) : (downChainList heavy steps v).length=steps := by
  induction steps generalizing v with
  | zero => rfl
  | succ steps ih => simp [downChainList,ih]

theorem downChainList_get {n : ℕ} (F : RootedForest n)
    (heavy : Fin n → Option (Fin n)) (hh : ∀ v,heavy v=heavyChild F v)
    (steps : ℕ) (v : Fin n) (i : ℕ) (hi : i<steps) :
    (downChainList heavy steps v)[i]'(by rw [downChainList_length];exact hi)=heavyDown F v i := by
  induction steps generalizing v i with
  | zero => omega
  | succ steps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [downChainList,List.getElem_cons_succ]
      rw [ih ((heavy v).getD v) i (by omega),hh]
      cases hp : heavyChild F v with
      | none =>
        simp only [Option.getD_none,heavyDown,hp]
        have hroot : ∀ j,heavyDown F v j=v := by
          intro j
          cases j <;> simp [heavyDown,hp]
        exact hroot i
      | some c => simp [heavyDown,hp]

def appendStoredDownChain {n : ℕ} (heavy : Fin n → Option (Fin n)) :
    ℕ → Fin n → Array (Fin n) → Comp (Array (Fin n))
  | 0,_,out => Comp.pure out
  | steps+1,v,out =>
    let child := Comp.emit .arrayRead (heavy v)
    let decoded := Comp.emit .branch child.val
    let remaining := Comp.emit .wordSub steps
    let next := Comp.emitN .arrayWrite 2 (out.push v)
    let tail := appendStoredDownChain heavy remaining.val (decoded.val.getD v) next.val
    {val := tail.val,trace := child.trace++decoded.trace++remaining.trace++next.trace++tail.trace}

@[simp] theorem appendStoredDownChain_val {n : ℕ} (heavy : Fin n → Option (Fin n))
    (steps : ℕ) (v : Fin n) (out : Array (Fin n)) :
    (appendStoredDownChain heavy steps v out).val.toList=out.toList++downChainList heavy steps v := by
  induction steps generalizing v out with
  | zero => simp [appendStoredDownChain,downChainList]
  | succ steps ih =>
    simp [appendStoredDownChain,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,
      downChainList,List.append_assoc]

@[simp] theorem appendStoredDownChain_cost {n : ℕ} (heavy : Fin n → Option (Fin n))
    (steps : ℕ) (v : Fin n) (out : Array (Fin n)) :
    (appendStoredDownChain heavy steps v out).cost=5*steps := by
  induction steps generalizing v out with
  | zero => rfl
  | succ steps ih =>
    unfold appendStoredDownChain
    simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_replicate,
      List.length_cons,List.length_nil]
    change 1+1+1+2+(appendStoredDownChain heavy steps _ _).cost=_
    rw [ih]
    omega

def buildStoredExtendedLadder {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (heavy : Fin n → Option (Fin n)) (top : Fin n) : Comp (Array (Fin n)) :=
  let h := Comp.emit .arrayRead (height top)
  let length := Comp.emit .wordAdd (h.val+1)
  let depth := Comp.emit .arrayRead (F.depth top)
  let shorter := Comp.emit .wordCmp (decide (length.val ≤ depth.val))
  let extension := if shorter.val then length.val else depth.val
  let up := buildStoredUpChain F extension top []
  let array := copyWordListToArray up.val #[]
  let down := appendStoredDownChain heavy length.val top array.val
  {val := down.val,trace := h.trace++length.trace++depth.trace++shorter.trace++up.trace++array.trace++down.trace}

theorem buildStoredExtendedLadder_toList {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (heavy : Fin n → Option (Fin n)) (top : Fin n) :
    (buildStoredExtendedLadder F height heavy top).val.toList=
      upChainList F (min (height top+1) (F.depth top)) top++
        downChainList heavy (height top+1) top := by
  simp only [buildStoredExtendedLadder,Comp.emit_val,appendStoredDownChain_val,
    copyWordListToArray_val,buildStoredUpChain_val,Array.toList_empty,List.nil_append,List.append_nil]
  by_cases h : height top+1 ≤ F.depth top
  · simp [h,min_eq_left h]
  · simp [h,min_eq_right (by omega : F.depth top ≤ height top+1)]

theorem buildStoredExtendedLadder_correct {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (heavy : Fin n → Option (Fin n))
    (hh : ∀ v,height v=treeHeight F v) (hc : ∀ v,heavy v=heavyChild F v) (top : Fin n) :
    (buildStoredExtendedLadder F height heavy top).val=extendedLadder F top := by
  apply Array.toList_inj.mp
  rw [buildStoredExtendedLadder_toList,hh]
  simp only [extendedLadder,Array.toList_ofFn]
  apply List.ext_getElem
  · simp [Nat.add_assoc]
  · intro i hi hj
    simp only [List.getElem_ofFn]
    by_cases h : i<min (treeHeight F top+1) (F.depth top)
    · rw [List.getElem_append_left (by rw [upChainList_length];exact h)]
      rw [upChainList_get F _ top i h]
      simp [h]
    · have hge : (upChainList F (min (treeHeight F top+1) (F.depth top)) top).length ≤ i := by
        rw [upChainList_length];omega
      simp only [List.getElem_append_right hge,upChainList_length]
      rw [downChainList_get F heavy hc _ top _ (by
        simp only [List.length_append,upChainList_length,downChainList_length] at hi
        omega)]
      simp [h]

theorem buildStoredExtendedLadder_cost {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (heavy : Fin n → Option (Fin n)) (top : Fin n) :
    (buildStoredExtendedLadder F height heavy top).cost ≤ 
      4+6*(min (height top+1) (F.depth top)+(height top+1)) := by
  unfold buildStoredExtendedLadder
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+1+1+1+(buildStoredUpChain F _ top []).cost+
    (copyWordListToArray _ #[]).cost+(appendStoredDownChain heavy _ top _).cost ≤ _
  rw [buildStoredUpChain_cost,copyWordListToArray_cost,appendStoredDownChain_cost,
    buildStoredUpChain_val,List.length_append,List.length_nil,upChainList_length]
  change 4+4*(if decide (height top+1 ≤ F.depth top) then height top+1 else F.depth top)+
    2*(if decide (height top+1 ≤ F.depth top) then height top+1 else F.depth top)+5*(height top+1) ≤ _
  by_cases h : height top+1 ≤ F.depth top
  · simp only [h,decide_true,ite_true,min_eq_left h]
    omega
  · simp only [h,decide_false,Bool.false_eq_true,ite_false,
      min_eq_right (by omega : F.depth top ≤ height top+1)]
    omega

def readStoredPathTop {n : ℕ} (F : RootedForest n)
    (heavy : Fin n → Option (Fin n)) (v : Fin n) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (F.parent v)) fun parent =>
  Comp.bind (Comp.emit .branch parent) fun parent =>
    match parent with
    | none => Comp.pure true
    | some p => Comp.bind (Comp.emit .arrayRead (heavy p)) fun child =>
        Comp.emit .wordCmp (decide (child≠some v))

@[simp] theorem readStoredPathTop_val {n : ℕ} (F : RootedForest n)
    (heavy : Fin n → Option (Fin n)) (hh : ∀ v,heavy v=heavyChild F v) (v : Fin n) :
    (readStoredPathTop F heavy v).val=isPathTop F v := by
  cases hp : F.parent v <;> simp [readStoredPathTop,isPathTop,hp,hh,Comp.bind_val',Comp.emit_val]

theorem readStoredPathTop_cost {n : ℕ} (F : RootedForest n)
    (heavy : Fin n → Option (Fin n)) (v : Fin n) : (readStoredPathTop F heavy v).cost ≤ 4 := by
  cases hp : F.parent v <;> simp [readStoredPathTop,hp,Comp.bind_cost',Comp.emit_cost]

def fillStoredLadders {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (heavy : Fin n → Option (Fin n)) :
    List (Fin n) → (Fin n → Array (Fin n)) → Comp (Fin n → Array (Fin n))
  | [],out => Comp.pure out
  | top::rest,out =>
    Comp.bind (readStoredPathTop F heavy top) fun active =>
    Comp.bind (if active then
      Comp.bind (buildStoredExtendedLadder F height heavy top) fun ladder =>
        Comp.emit .arrayWrite (Function.update out top ladder)
      else Comp.pure out) fun updated => fillStoredLadders F height heavy rest updated

theorem fillStoredLadders_correct {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (heavy : Fin n → Option (Fin n))
    (hh : ∀ v,height v=treeHeight F v) (hc : ∀ v,heavy v=heavyChild F v)
    (vertices : List (Fin n)) (out : Fin n → Array (Fin n)) (top : Fin n) :
    (fillStoredLadders F height heavy vertices out).val top=
      if top∈vertices ∧ isPathTop F top=true then extendedLadder F top else out top := by
  induction vertices generalizing out with
  | nil => simp [fillStoredLadders]
  | cons v rest ih =>
    simp only [fillStoredLadders,Comp.bind_val',readStoredPathTop_val F heavy hc v]
    by_cases hv : isPathTop F v=true
    · simp only [hv,ite_true,Comp.bind_val',Comp.emit_val,
        buildStoredExtendedLadder_correct F height heavy hh hc,ih]
      by_cases hm : top∈rest ∧ isPathTop F top=true
      · simp [hm]
      · by_cases he : top=v
        · subst v;simp [hv]
        · simp [hm,he]
    · simp only [hv,ite_false,Comp.pure_val,ih]
      by_cases he : top=v
      · subst v;simp [hv]
      · simp [he]

theorem fillStoredLadders_cost {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (heavy : Fin n → Option (Fin n))
    (hh : ∀ v,height v=treeHeight F v) (hc : ∀ v,heavy v=heavyChild F v)
    (vertices : List (Fin n)) (out : Fin n → Array (Fin n)) :
    (fillStoredLadders F height heavy vertices out).cost ≤ 9*vertices.length+
      6*(vertices.map (fun v => if isPathTop F v then (extendedLadder F v).size else 0)).sum := by
  induction vertices generalizing out with
  | nil => rfl
  | cons v rest ih =>
    have hf := readStoredPathTop_cost F heavy v
    have hl := buildStoredExtendedLadder_cost F height heavy v
    rw [hh,← extendedLadder_size F v] at hl
    simp only [fillStoredLadders,Comp.bind_cost',readStoredPathTop_val F heavy hc v,
      List.length_cons,List.map_cons,List.sum_cons]
    by_cases hv : isPathTop F v=true
    · simp only [hv,ite_true,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
      have hi := ih (Function.update out v (buildStoredExtendedLadder F height heavy v).val)
      omega
    · have hvf : isPathTop F v=false := by cases h : isPathTop F v <;> simp_all
      simp only [hvf,Bool.false_eq_true,ite_false,Comp.pure_cost,Comp.pure_val]
      have hi := ih out
      omega

noncomputable def buildStoredLadders {n : ℕ} (F : RootedForest n)
    (height : {table : Fin n → ℕ // ∀ v,table v=treeHeight F v})
    (heavy : {table : Fin n → Option (Fin n) // ∀ v,table v=heavyChild F v}) :
    Comp {table : Fin n → Array (Fin n) //
      ∀ top,isPathTop F top=true → table top=extendedLadder F top} := by
  let run := fillStoredLadders F height.val heavy.val (List.finRange n) (fun _ => #[])
  have hr : ∀ top,isPathTop F top=true → run.val top=extendedLadder F top := by
    intro top ht
    simp [run,fillStoredLadders_correct F height.val heavy.val height.property heavy.property,ht]
  exact {val := ⟨run.val,hr⟩,trace := run.trace}

theorem buildStoredLadders_cost {n : ℕ} (F : RootedForest n)
    (height : {table : Fin n → ℕ // ∀ v,table v=treeHeight F v})
    (heavy : {table : Fin n → Option (Fin n) // ∀ v,table v=heavyChild F v}) :
    (buildStoredLadders F height heavy).cost ≤ 21*n := by
  have hr := fillStoredLadders_cost F height.val heavy.val height.property heavy.property
    (List.finRange n) (fun _ => #[])
  have hs : ((List.finRange n).map
      (fun v => if isPathTop F v then (extendedLadder F v).size else 0)).sum ≤ 2*n := by
    rw [sumVertexWeights_eq_finite_sum _ (List.nodup_finRange n)]
    have hall : (List.finRange n).toFinset=Finset.univ := by ext v;simp
    rw [hall]
    simp only [Finset.sum_ite,Finset.sum_const_zero,Nat.add_zero]
    calc (∑ v ∈ Finset.univ.filter (fun v => isPathTop F v=true),(extendedLadder F v).size)
         ≤  ∑ v ∈ Finset.univ.filter (fun v => isPathTop F v=true),2*(treeHeight F v+1) := by
          apply Finset.sum_le_sum
          intro v hv
          exact extendedLadder_size_le_double F v
      _ = 2*(∑ v ∈ Finset.univ.filter (fun v => isPathTop F v=true),(treeHeight F v+1)) := by
          rw [← Finset.mul_sum]
      _  ≤  2*n := Nat.mul_le_mul_left 2 (sum_heavyPath_lengths_le F)
  simp only [List.length_finRange] at hr
  change (fillStoredLadders F height.val heavy.val (List.finRange n) (fun _ => #[])).cost ≤ _
  omega

end SSSP.Primitives
