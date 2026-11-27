import SSSP.Primitives.TreeQueryTableConstruction

/-! Actual scans of the represented Euler positions for whole-block minima. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

def scanEulerDepthMinimum {n : ℕ} (F : RootedForest n) (tour : Array (Fin n))
    (start : Fin tour.size) : (steps : ℕ) → start.val+steps < tour.size → Comp (Fin tour.size)
  | 0,_ => Comp.pure start
  | steps+1,h =>
    let previous := scanEulerDepthMinimum F tour start steps (by omega)
    let current := Comp.emit .wordAdd (⟨start.val+steps+1,h⟩ : Fin tour.size)
    let selected := storedMinDepthPosition F tour previous.val current.val
    {val := selected.val,trace := previous.trace++current.trace++selected.trace}

theorem scanEulerDepthMinimum_correct {n : ℕ} (F : RootedForest n) (tour : Array (Fin n))
    (start : Fin tour.size) (steps : ℕ) (h : start.val+steps < tour.size) :
    let selected := (scanEulerDepthMinimum F tour start steps h).val
    start.val ≤ selected.val ∧ selected.val ≤ start.val+steps ∧
      ∀ p : Fin tour.size, start.val ≤ p.val → p.val ≤ start.val+steps →
        F.depth tour[selected.val] ≤ F.depth tour[p.val] := by
  induction steps with
  | zero =>
    simp only [scanEulerDepthMinimum,Comp.pure_val]
    refine ⟨le_refl _,le_refl _,?_⟩
    intro p hp hq
    have he : p = start := Fin.ext (by omega)
    subst p
    exact le_refl _
  | succ steps ih =>
    have hp := ih (by omega)
    dsimp only [scanEulerDepthMinimum,Comp.emit_val]
    simp only [storedMinDepthPosition_val]
    refine ⟨?_,?_,?_⟩
    · rcases minDepthPos_eq_or F tour _ _ with he | he <;> rw [he]
      · exact hp.1
      · simp only [Fin.val_mk]
        omega
    · rcases minDepthPos_eq_or F tour _ _ with he | he <;> rw [he]
      · omega
      · exact le_refl _
    · intro p hpl hpr
      by_cases he : p.val = start.val+steps+1
      · have he' : p = (⟨start.val+steps+1,h⟩ : Fin tour.size) := Fin.ext he
        subst p
        exact minDepthPos_le_right F tour _ _
      · exact le_trans (minDepthPos_le_left F tour _ _) (hp.2.2 p hpl (by omega))

@[simp] theorem scanEulerDepthMinimum_cost {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (start : Fin tour.size) (steps : ℕ)
    (h : start.val+steps < tour.size) :
    (scanEulerDepthMinimum F tour start steps h).cost = 7*steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    unfold scanEulerDepthMinimum
    simp only [Comp.cost,List.length_append]
    change (scanEulerDepthMinimum F tour start steps _).cost+1+
      (storedMinDepthPosition F tour _ _).cost = _
    rw [ih,storedMinDepthPosition_cost]
    omega

/-- Fill the block-start array by addition, rather than evaluating products. -/
def blockStartPrefix (B blocks : ℕ) : (count : ℕ) → count ≤ blocks →
    Comp (ℕ × (Fin blocks → ℕ))
  | 0,_ => Comp.pure (0,fun _ => 0)
  | count+1,h =>
    let previous := blockStartPrefix B blocks count (by omega)
    let stored := Comp.emit .arrayWrite
      (Function.update previous.val.2 (⟨count,by omega⟩ : Fin blocks) previous.val.1)
    let next := Comp.emit .wordAdd (previous.val.1+B)
    {val := (next.val,stored.val),trace := previous.trace++stored.trace++next.trace}

theorem blockStartPrefix_start (B blocks count : ℕ) (h : count ≤ blocks) :
    (blockStartPrefix B blocks count h).val.1 = count*B := by
  induction count with
  | zero => simp [blockStartPrefix]
  | succ count ih =>
    simp only [blockStartPrefix,Comp.emit_val,ih,Nat.add_mul,Nat.one_mul]

theorem blockStartPrefix_table (B blocks count : ℕ) (h : count ≤ blocks)
    (b : Fin blocks) (hb : b.val < count) :
    (blockStartPrefix B blocks count h).val.2 b = b.val*B := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [blockStartPrefix,Comp.emit_val]
    by_cases he : b.val = count
    · have he' : b = (⟨count,by omega⟩ : Fin blocks) := Fin.ext he
      rw [he',Function.update_self,blockStartPrefix_start]
    · rw [Function.update_of_ne (show b ≠ (⟨count,by omega⟩ : Fin blocks) from
        fun hh => he (congrArg Fin.val hh))]
      exact ih (by omega) (by omega)

@[simp] theorem blockStartPrefix_cost (B blocks count : ℕ) (h : count ≤ blocks) :
    (blockStartPrefix B blocks count h).cost = 2*count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    unfold blockStartPrefix
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    change (blockStartPrefix B blocks count _).cost+1+1 = _
    rw [ih]
    omega

/-- The final block may be shorter than the universal micro-block size. -/
def scanStoredBlockMinimum {n : ℕ} (F : RootedForest n) (tour : Array (Fin n))
    (B : ℕ) (hB : 0 < B) (start : Fin tour.size) : Comp (Fin tour.size) :=
  let remaining := Comp.emitN .wordSub 2 (tour.size-1-start.val)
  let width := Comp.emit .wordSub (B-1)
  let smaller := Comp.emit .wordCmp (decide (remaining.val ≤ width.val))
  let count := if smaller.val then remaining.val else width.val
  let selected := scanEulerDepthMinimum F tour start count (by
    dsimp only [count,smaller,remaining,width,Comp.emitN_val,Comp.emit_val]
    simp only [decide_eq_true_eq]
    split_ifs <;> have hs := start.isLt <;> omega)
  {val := selected.val,trace := remaining.trace++width.trace++smaller.trace++selected.trace}

theorem scanStoredBlockMinimum_correct {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (B : ℕ) (hB : 0 < B) (start : Fin tour.size) :
    let selected := (scanStoredBlockMinimum F tour B hB start).val
    start.val ≤ selected.val ∧ selected.val < start.val+B ∧
      ∀ p : Fin tour.size, start.val ≤ p.val → p.val < start.val+B →
        F.depth tour[selected.val] ≤ F.depth tour[p.val] := by
  let steps := if tour.size-1-start.val ≤ B-1 then tour.size-1-start.val else B-1
  have hs := start.isLt
  have hc : start.val+steps < tour.size := by dsimp only [steps];split_ifs <;> omega
  have hm := scanEulerDepthMinimum_correct F tour start steps hc
  simp only [scanStoredBlockMinimum,Comp.emitN_val,Comp.emit_val,decide_eq_true_eq]
  let selected := (scanEulerDepthMinimum F tour start steps hc).val
  change start.val ≤ selected.val ∧ selected.val < start.val+B ∧
    ∀ p : Fin tour.size, start.val ≤ p.val → p.val < start.val+B →
      F.depth tour[selected.val] ≤ F.depth tour[p.val]
  refine ⟨hm.1,?_,?_⟩
  · have hb : steps ≤ B-1 := by dsimp only [steps]; split_ifs <;> omega
    omega
  · intro p hp hq
    apply hm.2.2 p hp
    have hp' := p.isLt
    dsimp only [steps]
    split_ifs <;> omega

theorem scanStoredBlockMinimum_cost {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (B : ℕ) (hB : 0 < B) (start : Fin tour.size) :
    (scanStoredBlockMinimum F tour B hB start).cost ≤ 4+7*(B-1) := by
  unfold scanStoredBlockMinimum
  simp only [Comp.cost,List.length_append,Comp.emitN,Comp.emit,
    List.length_replicate,List.length_cons,List.length_nil]
  change 2+1+1+(scanEulerDepthMinimum F tour start _ _).cost ≤ _
  rw [scanEulerDepthMinimum_cost]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

def IsEulerBlockMinimum {n blocks : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (B : ℕ) (b : Fin blocks) (selected : Fin tour.size) : Prop :=
  b.val*B ≤ selected.val ∧ selected.val < (b.val+1)*B ∧
    ∀ p : Fin tour.size, b.val*B ≤ p.val → p.val < (b.val+1)*B →
      F.depth tour[selected.val] ≤ F.depth tour[p.val]

theorem eulerBlockStart_lt (size B : ℕ) (hB : 0 < B)
    (b : Fin ((size+B-1)/B)) : b.val*B < size := by
  have h := le_trans (Nat.mul_le_mul_right B (Nat.succ_le_of_lt b.isLt))
    (Nat.div_mul_le_self (size+B-1) B)
  change (b.val+1)*B ≤ size+B-1 at h
  have he : (b.val+1)*B = b.val*B+B := by ring
  omega

def fillStoredBlockMinima {n : ℕ} (F : RootedForest n) (tour : Array (Fin n))
    (B : ℕ) (hB : 0 < B)
    (starts : Fin ((tour.size+B-1)/B) → ℕ)
    (hstarts : ∀ b, starts b = b.val*B) :
    List (Fin ((tour.size+B-1)/B)) →
    (Fin ((tour.size+B-1)/B) → Fin tour.size) →
    Comp (Fin ((tour.size+B-1)/B) → Fin tour.size)
  | [],table => Comp.pure table
  | b::rest,table =>
    let start := Comp.emit .arrayRead (starts b)
    let selected := scanStoredBlockMinimum F tour B hB
      ⟨start.val,by change starts b < tour.size;rw [hstarts];exact eulerBlockStart_lt _ _ hB b⟩
    let updated := Comp.emit .arrayWrite (Function.update table b selected.val)
    let tail := fillStoredBlockMinima F tour B hB starts hstarts rest updated.val
    {val := tail.val,trace := start.trace++selected.trace++updated.trace++tail.trace}

theorem fillStoredBlockMinima_correct {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (B : ℕ) (hB : 0 < B)
    (starts : Fin ((tour.size+B-1)/B) → ℕ) (hstarts : ∀ b, starts b = b.val*B)
    (vertices : List (Fin ((tour.size+B-1)/B)))
    (table : Fin ((tour.size+B-1)/B) → Fin tour.size)
    (b : Fin ((tour.size+B-1)/B)) :
    if b ∈ vertices then IsEulerBlockMinimum F tour B b
      ((fillStoredBlockMinima F tour B hB starts hstarts vertices table).val b)
    else (fillStoredBlockMinima F tour B hB starts hstarts vertices table).val b = table b := by
  induction vertices generalizing table with
  | nil => simp [fillStoredBlockMinima]
  | cons head rest ih =>
    simp only [fillStoredBlockMinima,Comp.emit_val]
    by_cases hm : b ∈ rest
    · have hi := ih (Function.update table head
        (scanStoredBlockMinimum F tour B hB ⟨starts head,by
          rw [hstarts];exact eulerBlockStart_lt _ _ hB head⟩).val)
      simpa only [hm,ite_true,List.mem_cons,true_or,or_true] using hi
    · have hi := ih (Function.update table head
        (scanStoredBlockMinimum F tour B hB ⟨starts head,by
          rw [hstarts];exact eulerBlockStart_lt _ _ hB head⟩).val)
      simp only [hm,ite_false] at hi
      by_cases he : b = head
      · subst head
        simp only [List.mem_cons_self,ite_true]
        rw [hi,Function.update_self]
        have hs := scanStoredBlockMinimum_correct F tour B hB
          ⟨starts b,by rw [hstarts];exact eulerBlockStart_lt _ _ hB b⟩
        simpa only [IsEulerBlockMinimum,hstarts,Nat.add_mul,Nat.one_mul] using hs
      · simp only [List.mem_cons,he,hm,or_self,ite_false]
        rw [hi,Function.update_of_ne he]

theorem fillStoredBlockMinima_cost {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (B : ℕ) (hB : 0 < B)
    (starts : Fin ((tour.size+B-1)/B) → ℕ) (hstarts : ∀ b, starts b = b.val*B)
    (vertices : List (Fin ((tour.size+B-1)/B)))
    (table : Fin ((tour.size+B-1)/B) → Fin tour.size) :
    (fillStoredBlockMinima F tour B hB starts hstarts vertices table).cost ≤
      (6+7*(B-1))*vertices.length := by
  induction vertices generalizing table with
  | nil => rfl
  | cons head rest ih =>
    have hs := scanStoredBlockMinimum_cost F tour B hB
      ⟨starts head,by rw [hstarts];exact eulerBlockStart_lt _ _ hB head⟩
    have hi := ih (Function.update table head
      (scanStoredBlockMinimum F tour B hB ⟨starts head,by
        rw [hstarts];exact eulerBlockStart_lt _ _ hB head⟩).val)
    unfold fillStoredBlockMinima
    simp only [Comp.cost,List.length_append,List.length_cons,Comp.emit,List.length_nil]
    change 1+(scanStoredBlockMinimum F tour B hB _).cost+1+
      (fillStoredBlockMinima F tour B hB starts hstarts rest _).cost ≤ _
    nlinarith

noncomputable def buildStoredBlockMinima {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (ht : 0 < tour.size) (B : ℕ) (hB : 0 < B) :
    Comp {table : Fin ((tour.size+B-1)/B) → Fin tour.size //
      ∀ b, IsEulerBlockMinimum F tour B b (table b)} := by
  let blocks := (tour.size+B-1)/B
  let starts := blockStartPrefix B blocks blocks (le_refl _)
  have hs : ∀ b, starts.val.2 b = b.val*B := fun b =>
    blockStartPrefix_table B blocks blocks (le_refl _) b b.isLt
  let minima := fillStoredBlockMinima F tour B hB starts.val.2 hs
    (List.finRange blocks) (fun _ => ⟨0,ht⟩)
  have hm : ∀ b, IsEulerBlockMinimum F tour B b (minima.val b) := by
    intro b
    have hh := fillStoredBlockMinima_correct F tour B hB starts.val.2 hs
      (List.finRange blocks) (fun _ => ⟨0,ht⟩) b
    simpa only [List.mem_finRange,ite_true] using hh
  exact {val := ⟨minima.val,hm⟩,trace := starts.trace++minima.trace}

theorem buildStoredBlockMinima_cost {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (ht : 0 < tour.size) (B : ℕ) (hB : 0 < B) :
    (buildStoredBlockMinima F tour ht B hB).cost ≤
      (8+7*(B-1))*((tour.size+B-1)/B) := by
  let blocks := (tour.size+B-1)/B
  let starts := blockStartPrefix B blocks blocks (le_refl _)
  have hs : ∀ b, starts.val.2 b = b.val*B := fun b =>
    blockStartPrefix_table B blocks blocks (le_refl _) b b.isLt
  have hc := fillStoredBlockMinima_cost F tour B hB starts.val.2 hs
    (List.finRange blocks) (fun _ => ⟨0,ht⟩)
  simp only [List.length_finRange] at hc
  have hp := blockStartPrefix_cost B blocks blocks (le_refl _)
  unfold buildStoredBlockMinima
  simp only [Comp.cost,List.length_append]
  change starts.cost + (fillStoredBlockMinima F tour B hB starts.val.2 hs
    (List.finRange blocks) (fun _ => ⟨0,ht⟩)).cost ≤ _
  change starts.cost = 2*blocks at hp
  change starts.cost + _ ≤ (8+7*(B-1))*blocks
  nlinarith

private theorem eulerBlockStart_ltWithCount {blocks : ℕ} (size B : ℕ) (hB : 0<B)
    (hblocks : blocks=(size+B-1)/B) (block : Fin blocks) : block.val*B<size :=
  eulerBlockStart_lt size B hB (Fin.cast hblocks block)

def fillStoredBlockMinimaWithCount {n blocks : ℕ} (F : RootedForest n) (tour : Array (Fin n))
    (B : ℕ) (hB : 0 < B) (hblocks : blocks=(tour.size+B-1)/B)
    (starts : Fin blocks → ℕ)
    (hstarts : ∀ b, starts b = b.val*B) :
    List (Fin blocks) →
    (Fin blocks → Fin tour.size) →
    Comp (Fin blocks → Fin tour.size)
  | [],table => Comp.pure table
  | b::rest,table =>
    let start := Comp.emit .arrayRead (starts b)
    let selected := scanStoredBlockMinimum F tour B hB
      ⟨start.val,by change starts b < tour.size;rw [hstarts];exact eulerBlockStart_ltWithCount _ _ hB hblocks b⟩
    let updated := Comp.emit .arrayWrite (Function.update table b selected.val)
    let tail := fillStoredBlockMinimaWithCount F tour B hB hblocks starts hstarts rest updated.val
    {val := tail.val,trace := start.trace++selected.trace++updated.trace++tail.trace}

theorem fillStoredBlockMinimaWithCount_correct {n blocks : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (B : ℕ) (hB : 0 < B) (hblocks : blocks=(tour.size+B-1)/B)
    (starts : Fin blocks → ℕ) (hstarts : ∀ b, starts b = b.val*B)
    (vertices : List (Fin blocks))
    (table : Fin blocks → Fin tour.size)
    (b : Fin blocks) :
    if b ∈ vertices then IsEulerBlockMinimum F tour B b
      ((fillStoredBlockMinimaWithCount F tour B hB hblocks starts hstarts vertices table).val b)
    else (fillStoredBlockMinimaWithCount F tour B hB hblocks starts hstarts vertices table).val b = table b := by
  induction vertices generalizing table with
  | nil => simp [fillStoredBlockMinimaWithCount]
  | cons head rest ih =>
    simp only [fillStoredBlockMinimaWithCount,Comp.emit_val]
    by_cases hm : b ∈ rest
    · have hi := ih (Function.update table head
        (scanStoredBlockMinimum F tour B hB ⟨starts head,by
          rw [hstarts];exact eulerBlockStart_ltWithCount _ _ hB hblocks head⟩).val)
      simpa only [hm,ite_true,List.mem_cons,true_or,or_true] using hi
    · have hi := ih (Function.update table head
        (scanStoredBlockMinimum F tour B hB ⟨starts head,by
          rw [hstarts];exact eulerBlockStart_ltWithCount _ _ hB hblocks head⟩).val)
      simp only [hm,ite_false] at hi
      by_cases he : b = head
      · subst head
        simp only [List.mem_cons_self,ite_true]
        rw [hi,Function.update_self]
        have hs := scanStoredBlockMinimum_correct F tour B hB
          ⟨starts b,by rw [hstarts];exact eulerBlockStart_ltWithCount _ _ hB hblocks b⟩
        simpa only [IsEulerBlockMinimum,hstarts,Nat.add_mul,Nat.one_mul] using hs
      · simp only [List.mem_cons,he,hm,or_self,ite_false]
        rw [hi,Function.update_of_ne he]

theorem fillStoredBlockMinimaWithCount_cost {n blocks : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (B : ℕ) (hB : 0 < B) (hblocks : blocks=(tour.size+B-1)/B)
    (starts : Fin blocks → ℕ) (hstarts : ∀ b, starts b = b.val*B)
    (vertices : List (Fin blocks))
    (table : Fin blocks → Fin tour.size) :
    (fillStoredBlockMinimaWithCount F tour B hB hblocks starts hstarts vertices table).cost ≤
      (6+7*(B-1))*vertices.length := by
  induction vertices generalizing table with
  | nil => rfl
  | cons head rest ih =>
    have hs := scanStoredBlockMinimum_cost F tour B hB
      ⟨starts head,by rw [hstarts];exact eulerBlockStart_ltWithCount _ _ hB hblocks head⟩
    have hi := ih (Function.update table head
      (scanStoredBlockMinimum F tour B hB ⟨starts head,by
        rw [hstarts];exact eulerBlockStart_ltWithCount _ _ hB hblocks head⟩).val)
    unfold fillStoredBlockMinimaWithCount
    simp only [Comp.cost,List.length_append,List.length_cons,Comp.emit,List.length_nil]
    change 1+(scanStoredBlockMinimum F tour B hB _).cost+1+
      (fillStoredBlockMinimaWithCount F tour B hB hblocks starts hstarts rest _).cost ≤ _
    nlinarith

noncomputable def buildStoredBlockMinimaWithCount {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (ht : 0 < tour.size) (B : ℕ) (hB : 0 < B)
    (blocks : ℕ) (hblocks : blocks=(tour.size+B-1)/B) :
    Comp {table : Fin blocks → Fin tour.size //
      ∀ b, IsEulerBlockMinimum F tour B b (table b)} := by
  let starts := blockStartPrefix B blocks blocks (le_refl _)
  have hs : ∀ b, starts.val.2 b = b.val*B := fun b =>
    blockStartPrefix_table B blocks blocks (le_refl _) b b.isLt
  let minima := fillStoredBlockMinimaWithCount F tour B hB hblocks starts.val.2 hs
    (List.finRange blocks) (fun _ => ⟨0,ht⟩)
  have hm : ∀ b, IsEulerBlockMinimum F tour B b (minima.val b) := by
    intro b
    have hh := fillStoredBlockMinimaWithCount_correct F tour B hB hblocks starts.val.2 hs
      (List.finRange blocks) (fun _ => ⟨0,ht⟩) b
    simpa only [List.mem_finRange,ite_true] using hh
  exact {val := ⟨minima.val,hm⟩,trace := starts.trace++minima.trace}

theorem buildStoredBlockMinimaWithCount_cost {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (ht : 0 < tour.size) (B : ℕ) (hB : 0 < B)
    (blocks : ℕ) (hblocks : blocks=(tour.size+B-1)/B) :
    (buildStoredBlockMinimaWithCount F tour ht B hB blocks hblocks).cost ≤
      (8+7*(B-1))*blocks := by
  let starts := blockStartPrefix B blocks blocks (le_refl _)
  have hs : ∀ b, starts.val.2 b = b.val*B := fun b =>
    blockStartPrefix_table B blocks blocks (le_refl _) b b.isLt
  have hc := fillStoredBlockMinimaWithCount_cost F tour B hB hblocks starts.val.2 hs
    (List.finRange blocks) (fun _ => ⟨0,ht⟩)
  simp only [List.length_finRange] at hc
  have hp := blockStartPrefix_cost B blocks blocks (le_refl _)
  unfold buildStoredBlockMinimaWithCount
  simp only [Comp.cost,List.length_append]
  change starts.cost + (fillStoredBlockMinimaWithCount F tour B hB hblocks starts.val.2 hs
    (List.finRange blocks) (fun _ => ⟨0,ht⟩)).cost ≤ _
  change starts.cost = 2*blocks at hp
  change starts.cost + _ ≤ (8+7*(B-1))*blocks
  nlinarith

end SSSP.Primitives
