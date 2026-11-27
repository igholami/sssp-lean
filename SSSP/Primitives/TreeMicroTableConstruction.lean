import SSSP.Primitives.TreeMicroDepthConstruction

/-! Fill universal micro-query tables from stored relative-depth scans. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def storedMicroQuery (depths : ℕ → StoredSignedDepth) (left right : ℕ) : Comp ℕ :=
  Comp.bind (Comp.emit .wordCmp (decide (left ≤ right))) fun ordered =>
    if ordered then storedMicroArgMinAux depths left (right-left) left
    else Comp.emit .wordAdd left

theorem storedMicroQuery_correct (mask B : ℕ) (depths : ℕ → StoredSignedDepth)
    (ht : ∀ i, i < B → storedSignedValue (depths i) = relDepthFromMask mask i)
    (left right : Fin B) :
    (storedMicroQuery depths left.val right.val).val = microArgMin mask left.val right.val := by
  by_cases h : left.val ≤ right.val
  · have hc := storedMicroArgMinAux_correct mask right.val depths
      (fun i hi => ht i (by have := right.isLt; omega)) left.val
      (right.val-left.val) left.val (by omega) h
    simpa [storedMicroQuery,microArgMin,h,Comp.bind_val',Comp.emit_val] using hc.1
  · simp [storedMicroQuery,microArgMin,h,Comp.bind_val',Comp.emit_val]

theorem storedMicroQuery_cost (B : ℕ) (depths : ℕ → StoredSignedDepth) (left right : Fin B) :
    (storedMicroQuery depths left.val right.val).cost ≤ 2+7*B := by
  by_cases h : left.val ≤ right.val
  · simp only [storedMicroQuery,Comp.bind_cost',Comp.emit_val,h,decide_true,
      Bool.true_eq,ite_true,Comp.emit_cost,storedMicroArgMinAux_cost]
    have := right.isLt
    omega
  · simp [storedMicroQuery,h,Comp.bind_cost',Comp.emit_cost]

def fillMicroCells {B : ℕ} (depths : ℕ → StoredSignedDepth) :
    List (Fin B × Fin B) → ((Fin B × Fin B) → ℕ) → Comp ((Fin B × Fin B) → ℕ)
  | [],table => Comp.pure table
  | cell::rest,table =>
    Comp.bind (storedMicroQuery depths cell.1.val cell.2.val) fun answer =>
    Comp.bind (Comp.emit .arrayWrite (Function.update table cell answer)) fun updated =>
      fillMicroCells depths rest updated

theorem fillMicroCells_correct {B : ℕ} (mask : ℕ) (depths : ℕ → StoredSignedDepth)
    (ht : ∀ i, i < B → storedSignedValue (depths i) = relDepthFromMask mask i)
    (cells : List (Fin B × Fin B)) (table : (Fin B × Fin B) → ℕ) (cell : Fin B × Fin B) :
    (fillMicroCells depths cells table).val cell =
      if cell ∈ cells then microArgMin mask cell.1.val cell.2.val else table cell := by
  induction cells generalizing table with
  | nil => simp [fillMicroCells]
  | cons head rest ih =>
    simp only [fillMicroCells,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : cell ∈ rest
    · simp [hm]
    · by_cases he : cell = head
      · subst head
        simp [hm,storedMicroQuery_correct mask B depths ht cell.1 cell.2]
      · simp [hm,he,Function.update_of_ne he]

theorem fillMicroCells_cost {B : ℕ} (depths : ℕ → StoredSignedDepth)
    (cells : List (Fin B × Fin B)) (table : (Fin B × Fin B) → ℕ) :
    (fillMicroCells depths cells table).cost ≤ (3+7*B)*cells.length := by
  induction cells generalizing table with
  | nil => rfl
  | cons cell rest ih =>
    have hc := storedMicroQuery_cost B depths cell.1 cell.2
    simp only [fillMicroCells,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    have hi := ih (Function.update table cell (storedMicroQuery depths cell.1.val cell.2.val).val)
    nlinarith

/-- Every cell is overwritten by its scanned answer; the initial function is an
unused default outside the finite table's represented cells. -/
def buildStoredMicroMask (mask B : ℕ) : Comp ((Fin B × Fin B) → ℕ) :=
  Comp.bind (microDepthPrefix mask B) fun depths =>
    fillMicroCells depths ((List.finRange B).product (List.finRange B)) (fun _ => 0)

@[simp] theorem buildStoredMicroMask_correct (mask B : ℕ) (cell : Fin B × Fin B) :
    (buildStoredMicroMask mask B).val cell = microArgMin mask cell.1.val cell.2.val := by
  simp only [buildStoredMicroMask,Comp.bind_val']
  rw [fillMicroCells_correct mask _ (fun i hi => microDepthPrefix_correct mask B i (by omega))]
  rcases cell with ⟨left,right⟩
  have hm : (left,right) ∈ (List.finRange B).product (List.finRange B) :=
    List.mem_product.mpr ⟨List.mem_finRange left,List.mem_finRange right⟩
  rw [if_pos hm]

theorem buildStoredMicroMask_cost (mask B : ℕ) :
    (buildStoredMicroMask mask B).cost ≤ 1+5*B+(3+7*B)*(B*B) := by
  simp only [buildStoredMicroMask,Comp.bind_cost',microDepthPrefix_cost]
  have h := fillMicroCells_cost (microDepthPrefix mask B).val
    ((List.finRange B).product (List.finRange B)) (fun _ => 0)
  have hlen : ((List.finRange B).product (List.finRange B)).length = B*B := by
    exact (List.length_product (List.finRange B) (List.finRange B)).trans (by simp)
  rw [hlen] at h
  omega

def fillMicroMasks (B masks : ℕ) : List (Fin masks) →
    (Fin masks → (Fin B × Fin B) → ℕ) → Comp (Fin masks → (Fin B × Fin B) → ℕ)
  | [],table => Comp.pure table
  | mask::rest,table =>
    Comp.bind (buildStoredMicroMask mask.val B) fun row =>
    Comp.bind (Comp.emit .arrayWrite (Function.update table mask row)) fun updated =>
      fillMicroMasks B masks rest updated

theorem fillMicroMasks_correct (B masks : ℕ) (indices : List (Fin masks))
    (table : Fin masks → (Fin B × Fin B) → ℕ) (mask : Fin masks) (cell : Fin B × Fin B) :
    (fillMicroMasks B masks indices table).val mask cell =
      if mask ∈ indices then microArgMin mask.val cell.1.val cell.2.val else table mask cell := by
  induction indices generalizing table with
  | nil => simp [fillMicroMasks]
  | cons head rest ih =>
    simp only [fillMicroMasks,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : mask ∈ rest
    · simp [hm]
    · by_cases he : mask = head
      · subst head
        simp [hm,buildStoredMicroMask_correct]
      · simp [hm,he,Function.update_of_ne he]

theorem fillMicroMasks_cost (B masks : ℕ) (indices : List (Fin masks))
    (table : Fin masks → (Fin B × Fin B) → ℕ) :
    (fillMicroMasks B masks indices table).cost ≤
      (2+5*B+(3+7*B)*(B*B))*indices.length := by
  induction indices generalizing table with
  | nil => rfl
  | cons mask rest ih =>
    have hc := buildStoredMicroMask_cost mask.val B
    simp only [fillMicroMasks,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    have hi := ih (Function.update table mask (buildStoredMicroMask mask.val B).val)
    nlinarith

/-- All sign-mask rows and all finite interval cells are explicitly constructed.
The enumeration size comes from the returned counted word-shift register. -/
def buildStoredMicroTable (B : ℕ) : Comp
    { table : Fin (2^(B-1)) → Fin B → Fin B → Fin B //
      ∀ mask left right, (table mask left right).val = microArgMin mask.val left.val right.val } := by
  let count := Comp.bind (Comp.emit .wordSub (B-1)) fun exponent=>
    Comp.emit .wordShift (2^exponent)
  have hcount : count.val=2^(B-1) := rfl
  let rows := fillMicroMasks B count.val (List.finRange count.val) (fun _ _=>0)
  have hrows : ∀mask cell, rows.val mask cell=microArgMin mask.val cell.1.val cell.2.val := by
    intro mask cell
    simp [rows,fillMicroMasks_correct]
  have hbound : ∀mask (left right : Fin B), rows.val mask (left,right)<B := by
    intro mask left right
    rw [hrows]
    change microArgMin mask.val left.val right.val<B
    by_cases h : left.val≤right.val
    · have hm := (microArgMin_spec mask.val left.val right.val h).2.1
      have hr := right.isLt
      omega
    · simp [microArgMin,h]
  let table : Fin (2^(B-1))→Fin B→Fin B→Fin B := fun mask left right=>
    ⟨rows.val (Fin.cast hcount.symm mask) (left,right),hbound _ left right⟩
  have correct : ∀mask left right,(table mask left right).val=microArgMin mask.val left.val right.val := by
    intro mask left right
    exact hrows (Fin.cast hcount.symm mask) (left,right)
  exact ⟨⟨table,correct⟩,count.trace++rows.trace⟩

theorem buildStoredMicroTable_cost (B : ℕ) :
    (buildStoredMicroTable B).cost ≤
      (4+5*B+(3+7*B)*(B*B))*(2^(B-1)) := by
  let count := Comp.bind (Comp.emit .wordSub (B-1)) fun exponent=>
    Comp.emit .wordShift (2^exponent)
  have hcount : count.val=2^(B-1) := rfl
  have hc : count.cost=2 := rfl
  let rows := fillMicroMasks B count.val (List.finRange count.val) (fun _ _=>0)
  have hr := fillMicroMasks_cost B count.val (List.finRange count.val) (fun _ _=>0)
  rw [List.length_finRange] at hr
  change rows.cost≤_ at hr
  conv at hr=>rhs;rw [hcount]
  have hp : 1≤2^(B-1) := Nat.one_le_pow _ _ (by omega)
  unfold buildStoredMicroTable
  simp only [Comp.cost,List.length_append]
  change count.cost+rows.cost≤_
  nlinarith only [hr,hc,hp]

end SSSP.Primitives
