import SSSP.Primitives.TreeQueriesCore

/-! Concrete, traced preprocessing tables for the Euler-tour query backend.
The mathematical functions in TreeQueries are used only in correctness proofs. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

/-- One halving-recurrence step for a stored integer floor-log table. -/
def floorLogTableStep (M:ℕ) (i:Fin (M+1)) (table:Fin (M+1)→ℕ) : Comp (Fin (M+1)→ℕ) :=
  Comp.bind (Comp.emit .wordCmp (decide (i.val<2))) fun small=>
    if small then Comp.emit .arrayWrite (Function.update table i 0)
    else
      Comp.bind (Comp.emit .wordShift (⟨i.val/2,by omega⟩:Fin (M+1))) fun half=>
      Comp.bind (Comp.emit .arrayRead (table half)) fun previous=>
      Comp.bind (Comp.emit .wordAdd (previous+1)) fun value=>
        Comp.emit .arrayWrite (Function.update table i value)

@[simp] theorem floorLogTableStep_val (M:ℕ) (i:Fin (M+1)) (table:Fin (M+1)→ℕ) :
    (floorLogTableStep M i table).val=Function.update table i
      (if i.val<2 then 0 else table ⟨i.val/2,by omega⟩+1) := by
  by_cases h:i.val<2 <;> simp [floorLogTableStep,Comp.bind_val',Comp.emit_val,h]

theorem floorLogTableStep_cost (M:ℕ) (i:Fin (M+1)) (table:Fin (M+1)→ℕ) :
    (floorLogTableStep M i table).cost≤5 := by
  by_cases h:i.val<2 <;> simp [floorLogTableStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,h]

def floorLogTablePrefix (M:ℕ) : (count:ℕ)→count≤M+1→Comp (Fin (M+1)→ℕ)
  | 0,_=>Comp.emitN .arrayWrite (M+1) (fun _=>0)
  | count+1,hc=>Comp.bind (floorLogTablePrefix M count (by omega)) fun table=>
      floorLogTableStep M ⟨count,by omega⟩ table

theorem floorLogTablePrefix_correct (M count:ℕ) (hc:count≤M+1)
    (i:Fin (M+1)) (hi:i.val<count) :
    (floorLogTablePrefix M count hc).val i=Nat.log 2 i.val := by
  induction count generalizing i with
  | zero=>omega
  | succ count ih=>
    simp only [floorLogTablePrefix,Comp.bind_val',floorLogTableStep_val]
    by_cases he:i.val=count
    · have heq:i=(⟨count,by omega⟩:Fin (M+1)):=Fin.ext he
      rw [heq,Function.update_self]
      simp only [Fin.val_mk]
      by_cases hsmall:count<2
      · simp [hsmall,Nat.log_of_lt hsmall]
      · simp only [hsmall,↓reduceIte]
        have hh:count/2<count:=Nat.div_lt_self (by omega) (by decide)
        rw [ih (by omega) ⟨count/2,by omega⟩ hh]
        exact (Nat.log_of_one_lt_of_le (by decide:1<2) (by omega:2≤count)).symm
    · have hne:i≠(⟨count,by omega⟩:Fin (M+1)):=fun hh=>he (congrArg Fin.val hh)
      rw [Function.update_of_ne hne]
      exact ih (by omega) i (by omega)

theorem floorLogTablePrefix_cost (M count:ℕ) (hc:count≤M+1) :
    (floorLogTablePrefix M count hc).cost≤M+1+5*count := by
  induction count with
  | zero=>simp [floorLogTablePrefix]
  | succ count ih=>
    have h:=floorLogTableStep_cost M ⟨count,by omega⟩ (floorLogTablePrefix M count (by omega)).val
    have hr:=ih (by omega)
    simp only [floorLogTablePrefix,Comp.bind_cost']
    omega

/-- Linear-time floor logarithms; no integer logarithm is used by the program. -/
def buildStoredFloorLogTable (M:ℕ) :
    Comp {table:Fin (M+1)→ℕ // ∀i,table i=Nat.log 2 i.val} :=
  let run:=floorLogTablePrefix M (M+1) (le_refl _)
  {val:=⟨run.val,fun i=>floorLogTablePrefix_correct M (M+1) (le_refl _) i i.isLt⟩,
   trace:=run.trace}

theorem buildStoredFloorLogTable_cost (M:ℕ) :
    (buildStoredFloorLogTable M).cost≤6*(M+1) := by
  have h:=floorLogTablePrefix_cost M (M+1) (le_refl _)
  change (floorLogTablePrefix M (M+1) (le_refl _)).cost≤_
  omega

/-- Record the first occurrence by scanning the actual Euler-tour array. -/
def firstOccurrenceStep {n:ℕ} (tour:Array (Fin n)) (p:Fin tour.size)
    (table:Fin n→Option (Fin tour.size)) : Comp (Fin n→Option (Fin tour.size)) :=
  Comp.bind (Comp.emit .arrayRead tour[p.val]) fun vertex=>
  Comp.bind (Comp.emit .arrayRead (table vertex)) fun previous=>
  Comp.bind (Comp.emit .branch previous) fun previous=>
    match previous with
    | none=>Comp.emit .arrayWrite (Function.update table vertex (some p))
    | some _=>Comp.pure table

@[simp] theorem firstOccurrenceStep_val {n:ℕ} (tour:Array (Fin n)) (p:Fin tour.size)
    (table:Fin n→Option (Fin tour.size)) :
    (firstOccurrenceStep tour p table).val=
      if table tour[p.val]=none then Function.update table tour[p.val] (some p) else table := by
  cases h:table tour[p.val] <;> simp [firstOccurrenceStep,Comp.bind_val',Comp.emit_val,h]

theorem firstOccurrenceStep_cost {n:ℕ} (tour:Array (Fin n)) (p:Fin tour.size)
    (table:Fin n→Option (Fin tour.size)) : (firstOccurrenceStep tour p table).cost≤4 := by
  cases h:table tour[p.val] <;> simp [firstOccurrenceStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,h]

def firstOccurrencePrefix {n:ℕ} (tour:Array (Fin n)) :
    (count:ℕ)→count≤tour.size→Comp (Fin n→Option (Fin tour.size))
  | 0,_=>Comp.emitN .arrayWrite n (fun _=>none)
  | count+1,hc=>Comp.bind (firstOccurrencePrefix tour count (by omega)) fun table=>
      firstOccurrenceStep tour ⟨count,by omega⟩ table

/-- Every returned position is the earliest occurrence in the scanned prefix;
none means that the vertex has not occurred. -/
def FirstOccurrenceInvariant {n:ℕ} (tour:Array (Fin n)) (count:ℕ)
    (table:Fin n→Option (Fin tour.size)) : Prop :=
  ∀v,match table v with
    | none=>∀p:Fin tour.size,p.val<count→tour[p.val]≠v
    | some p=>p.val<count ∧ tour[p.val]=v ∧
        ∀q:Fin tour.size,q.val<p.val→tour[q.val]≠v

theorem firstOccurrencePrefix_correct {n:ℕ} (tour:Array (Fin n)) (count:ℕ)
    (hc:count≤tour.size) : FirstOccurrenceInvariant tour count (firstOccurrencePrefix tour count hc).val := by
  induction count with
  | zero=>intro v p hp;omega
  | succ count ih=>
    let table:=(firstOccurrencePrefix tour count (by omega)).val
    let p:Fin tour.size:=⟨count,by omega⟩
    have ht:FirstOccurrenceInvariant tour count table:=ih (by omega)
    change FirstOccurrenceInvariant tour (count+1) (firstOccurrenceStep tour p table).val
    rw [firstOccurrenceStep_val]
    by_cases hnone:table tour[p.val]=none
    · rw [if_pos hnone]
      intro v
      by_cases he:v=tour[p.val]
      · subst v
        rw [Function.update_self]
        refine ⟨by dsimp [p];omega,rfl,?_⟩
        have hh:=ht tour[p.val]
        rw [hnone] at hh
        exact hh
      · rw [Function.update_of_ne he]
        have hh:=ht v
        cases ho:table v with
        | none=>
          rw [ho] at hh
          intro q hq
          by_cases heq:q.val=count
          · have hqp:q=p:=Fin.ext heq
            subst q
            exact Ne.symm he
          · exact hh q (by omega)
        | some old=>
          rw [ho] at hh
          exact ⟨by omega,hh.2⟩
    · rw [if_neg hnone]
      intro v
      have hh:=ht v
      cases ho:table v with
      | none=>
        rw [ho] at hh
        intro q hq
        by_cases heq:q.val=count
        · have hqp:q=p:=Fin.ext heq
          subst q
          intro he
          rw [he,ho] at hnone
          exact hnone rfl
        · exact hh q (by omega)
      | some old=>
        rw [ho] at hh
        exact ⟨by omega,hh.2⟩

theorem firstOccurrencePrefix_cost {n:ℕ} (tour:Array (Fin n)) (count:ℕ) (hc:count≤tour.size) :
    (firstOccurrencePrefix tour count hc).cost≤n+4*count := by
  induction count with
  | zero=>simp [firstOccurrencePrefix]
  | succ count ih=>
    have hr:=ih (by omega)
    have hs:=firstOccurrenceStep_cost tour ⟨count,by omega⟩ (firstOccurrencePrefix tour count (by omega)).val
    simp only [firstOccurrencePrefix,Comp.bind_cost']
    omega

def buildStoredFirstOccurrences {n:ℕ} (tour:Array (Fin n)) :
    Comp (Fin n→Option (Fin tour.size)) := firstOccurrencePrefix tour tour.size (le_refl _)

theorem buildStoredFirstOccurrences_cost {n:ℕ} (tour:Array (Fin n)) :
    (buildStoredFirstOccurrences tour).cost≤n+4*tour.size := firstOccurrencePrefix_cost tour _ _

theorem buildStoredFirstOccurrences_covered {n:ℕ} (tour:Array (Fin n))
    (v:Fin n) (hv:v∈tour.toList) :
    ∃p,(buildStoredFirstOccurrences tour).val v=some p ∧ tour[p.val]=v := by
  have hinv:FirstOccurrenceInvariant tour tour.size (buildStoredFirstOccurrences tour).val :=
    firstOccurrencePrefix_correct tour tour.size (le_refl _)
  have ht:=hinv v
  cases h:(buildStoredFirstOccurrences tour).val v with
  | none=>
    obtain ⟨i,hi,he⟩:=List.getElem_of_mem hv
    have hp: i<tour.size:=by simpa using hi
    rw [h] at ht
    exact False.elim (ht ⟨i,hp⟩ hp (by simpa using he))
  | some p=>
    rw [h] at ht
    exact ⟨p,rfl,ht.2.1⟩


/-- Compare depths through returned Euler positions using only indexed reads
and a word comparison. -/
def storedMinDepthPosition {n:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (p q:Fin tour.size) : Comp (Fin tour.size) :=
  Comp.bind (Comp.emit .arrayRead tour[p.val]) fun pv=>
  Comp.bind (Comp.emit .arrayRead (F.depth pv)) fun pd=>
  Comp.bind (Comp.emit .arrayRead tour[q.val]) fun qv=>
  Comp.bind (Comp.emit .arrayRead (F.depth qv)) fun qd=>
  Comp.bind (Comp.emit .wordCmp (decide (pd≤qd))) fun left=>
    Comp.emit .arrayWrite (if left then p else q)

@[simp] theorem storedMinDepthPosition_val {n:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (p q:Fin tour.size) :
    (storedMinDepthPosition F tour p q).val=minDepthPos F tour p q := by
  by_cases h:F.depth tour[p.val]≤F.depth tour[q.val] <;>
    simp [storedMinDepthPosition,minDepthPos,Comp.bind_val',Comp.emit_val,h]

@[simp] theorem storedMinDepthPosition_cost {n:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (p q:Fin tour.size) : (storedMinDepthPosition F tour p q).cost=6 := rfl

/-- One whole-block sparse-table entry uses two values from the preceding row. -/
def sparseRowEntry {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) (b:Fin blocks) : Comp (Fin tour.size) :=
  Comp.bind (Comp.emit .wordAdd (b.val+jump)) fun next=>
  Comp.bind (Comp.emit .wordCmp (decide (next<blocks))) fun _=>
    if hn:next<blocks then
      Comp.bind (Comp.emit .arrayRead (previous b)) fun left=>
      Comp.bind (Comp.emit .arrayRead (previous ⟨next,hn⟩)) fun right=>
        storedMinDepthPosition F tour left right
    else Comp.emit .arrayRead (previous b)

@[simp] theorem sparseRowEntry_val {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) (b:Fin blocks) :
    (sparseRowEntry F tour previous jump b).val=
      if hn:b.val+jump<blocks then minDepthPos F tour (previous b) (previous ⟨b.val+jump,hn⟩)
      else previous b := by
  by_cases h:b.val+jump<blocks
  · by_cases hd:F.depth tour[(previous b).val]≤F.depth tour[(previous ⟨b.val+jump,h⟩).val]
    · simp [sparseRowEntry,storedMinDepthPosition,minDepthPos,Comp.bind,Comp.emit,h,hd]
    · simp [sparseRowEntry,storedMinDepthPosition,minDepthPos,Comp.bind,Comp.emit,h,hd]
  · simp [sparseRowEntry,storedMinDepthPosition,minDepthPos,Comp.bind,Comp.emit,h]

theorem sparseRowEntry_cost {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) (b:Fin blocks) :
    (sparseRowEntry F tour previous jump b).cost≤10 := by
  by_cases h:b.val+jump<blocks <;>
    simp [sparseRowEntry,storedMinDepthPosition,Comp.bind,Comp.emit,Comp.cost,h]

def sparseRowLoop {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) :
    List (Fin blocks)→(Fin blocks→Fin tour.size)→Comp (Fin blocks→Fin tour.size)
  | [],out=>Comp.pure out
  | b::rest,out=>Comp.bind (sparseRowEntry F tour previous jump b) fun entry=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out b entry)) fun next=>
        sparseRowLoop F tour previous jump rest next

theorem sparseRowLoop_val {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) (items:List (Fin blocks))
    (out:Fin blocks→Fin tour.size) (b:Fin blocks) :
    (sparseRowLoop F tour previous jump items out).val b=
      if b∈items then (sparseRowEntry F tour previous jump b).val else out b := by
  induction items generalizing out with
  | nil=>simp [sparseRowLoop]
  | cons c rest ih=>
    simp only [sparseRowLoop,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm:b∈rest
    · simp [hm]
    · by_cases he:b=c
      · subst c;simp [hm,Function.update_self]
      · simp [hm,he,Function.update_of_ne he]

theorem sparseRowLoop_cost {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) (items:List (Fin blocks))
    (out:Fin blocks→Fin tour.size) :
    (sparseRowLoop F tour previous jump items out).cost≤11*items.length := by
  induction items generalizing out with
  | nil=>simp [sparseRowLoop]
  | cons b rest ih=>
    have hs:=sparseRowEntry_cost F tour previous jump b
    have hr:=ih (Function.update out b (sparseRowEntry F tour previous jump b).val)
    simp only [sparseRowLoop,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    omega

def buildStoredSparseRow {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) : Comp (Fin blocks→Fin tour.size) :=
  sparseRowLoop F tour previous jump (List.finRange blocks) previous

@[simp] theorem buildStoredSparseRow_val {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) (b:Fin blocks) :
    (buildStoredSparseRow F tour previous jump).val b=
      if hn:b.val+jump<blocks then minDepthPos F tour (previous b) (previous ⟨b.val+jump,hn⟩)
      else previous b := by
  simp [buildStoredSparseRow,sparseRowLoop_val,sparseRowEntry_val]

theorem buildStoredSparseRow_cost {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (previous:Fin blocks→Fin tour.size) (jump:ℕ) :
    (buildStoredSparseRow F tour previous jump).cost≤11*blocks := by
  simpa only [buildStoredSparseRow,List.length_finRange] using
    sparseRowLoop_cost F tour previous jump (List.finRange blocks) previous

/-- The returned row is exactly the whole-block recurrence used by LCA. -/
theorem buildStoredSparseRow_correct {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (blockMin:Fin blocks→Fin tour.size) (level:ℕ) :
    (buildStoredSparseRow F tour (sparseTableFn F tour blocks blockMin level) (2^level)).val=
      sparseTableFn F tour blocks blockMin (level+1) := by
  funext b
  rw [buildStoredSparseRow_val]
  rfl


/-- Store row zero, then construct each later row from the retained preceding
row. Entries beyond the requested prefix are irrelevant placeholders. -/
def storedSparsePrefix {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (blockMin:Fin blocks→Fin tour.size) : ℕ→Comp (ℕ→Fin blocks→Fin tour.size)
  | 0=>Comp.emit .arrayWrite (fun _=>blockMin)
  | count+1=>Comp.bind (storedSparsePrefix F tour blockMin count) fun table=>
      Comp.bind (Comp.emit .arrayRead (table count)) fun previous=>
      Comp.bind (Comp.emit .wordShift (2^count)) fun jump=>
      Comp.bind (buildStoredSparseRow F tour previous jump) fun row=>
        Comp.emit .arrayWrite (Function.update table (count+1) row)

theorem storedSparsePrefix_correct {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (blockMin:Fin blocks→Fin tour.size) (count level:ℕ) (hl:level≤count) :
    (storedSparsePrefix F tour blockMin count).val level=sparseTableFn F tour blocks blockMin level := by
  induction count generalizing level with
  | zero=>
    have he:level=0:=by omega
    rw [he]
    rfl
  | succ count ih=>
    simp only [storedSparsePrefix,Comp.bind_val',Comp.emit_val]
    by_cases he:level=count+1
    · subst level
      rw [Function.update_self,ih count (le_refl _)]
      exact buildStoredSparseRow_correct F tour blockMin count
    · rw [Function.update_of_ne he]
      exact ih level (by omega)

theorem storedSparsePrefix_cost {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (blockMin:Fin blocks→Fin tour.size) (count:ℕ) :
    (storedSparsePrefix F tour blockMin count).cost≤1+(11*blocks+3)*count := by
  induction count with
  | zero=>simp [storedSparsePrefix]
  | succ count ih=>
    have hs:=buildStoredSparseRow_cost F tour ((storedSparsePrefix F tour blockMin count).val count) (2^count)
    simp only [storedSparsePrefix,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,
      Nat.mul_add,Nat.mul_one]
    omega

def buildStoredSparseTable {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (blockMin:Fin blocks→Fin tour.size) (additionalRows:ℕ) :
    Comp (Fin (additionalRows+1)→Fin blocks→Fin tour.size) :=
  Comp.bind (storedSparsePrefix F tour blockMin additionalRows) fun table=>
    Comp.pure (fun level=>table level.val)

@[simp] theorem buildStoredSparseTable_correct {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (blockMin:Fin blocks→Fin tour.size) (additionalRows:ℕ) (level:Fin (additionalRows+1)) :
    (buildStoredSparseTable F tour blockMin additionalRows).val level=
      sparseTableFn F tour blocks blockMin level.val :=
  storedSparsePrefix_correct F tour blockMin additionalRows level.val (by omega)

theorem buildStoredSparseTable_cost {n blocks:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (blockMin:Fin blocks→Fin tour.size) (additionalRows:ℕ) :
    (buildStoredSparseTable F tour blockMin additionalRows).cost≤1+(11*blocks+3)*additionalRows := by
  simpa only [buildStoredSparseTable,Comp.bind_cost',Comp.pure_cost,Nat.add_zero] using
    storedSparsePrefix_cost F tour blockMin additionalRows


/-- Decode an already stored occurrence; zero is an unused fallback when the
coverage certificate guarantees that the optional entry is present. -/
def readStoredFirstPosition {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size)
    (table:Fin n→Option (Fin tour.size)) (v:Fin n) : Comp (Fin tour.size) :=
  Comp.bind (Comp.emit .arrayRead (table v)) fun entry=>
  Comp.bind (Comp.emit .branch entry) fun entry=>
    match entry with
    | none=>Comp.emit .wordAdd ⟨0,ht⟩
    | some p=>Comp.emit .wordAdd p

@[simp] theorem readStoredFirstPosition_val {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size)
    (table:Fin n→Option (Fin tour.size)) (v:Fin n) :
    (readStoredFirstPosition tour ht table v).val=(table v).getD ⟨0,ht⟩ := by
  cases h:table v <;> simp [readStoredFirstPosition,Comp.bind_val',Comp.emit_val,h]

@[simp] theorem readStoredFirstPosition_cost {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size)
    (table:Fin n→Option (Fin tour.size)) (v:Fin n) :
    (readStoredFirstPosition tour ht table v).cost=3 := by
  cases h:table v <;> simp [readStoredFirstPosition,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,h]

def materializeFirstPositions {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size)
    (table:Fin n→Option (Fin tour.size)) :
    List (Fin n)→(Fin n→Fin tour.size)→Comp (Fin n→Fin tour.size)
  | [],out=>Comp.pure out
  | v::rest,out=>Comp.bind (readStoredFirstPosition tour ht table v) fun position=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out v position)) fun next=>
        materializeFirstPositions tour ht table rest next

theorem materializeFirstPositions_val {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size)
    (table:Fin n→Option (Fin tour.size)) (vertices:List (Fin n)) (out:Fin n→Fin tour.size) (v:Fin n) :
    (materializeFirstPositions tour ht table vertices out).val v=
      if v∈vertices then (table v).getD ⟨0,ht⟩ else out v := by
  induction vertices generalizing out with
  | nil=>simp [materializeFirstPositions]
  | cons w rest ih=>
    simp only [materializeFirstPositions,Comp.bind_val',Comp.emit_val,readStoredFirstPosition_val,ih]
    by_cases hm:v∈rest
    · simp [hm]
    · by_cases he:v=w
      · subst w;simp [hm,Function.update_self]
      · simp [hm,he,Function.update_of_ne he]

theorem materializeFirstPositions_cost {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size)
    (table:Fin n→Option (Fin tour.size)) (vertices:List (Fin n)) (out:Fin n→Fin tour.size) :
    (materializeFirstPositions tour ht table vertices out).cost≤4*vertices.length := by
  induction vertices generalizing out with
  | nil=>simp [materializeFirstPositions]
  | cons v rest ih=>
    have hr:=ih (Function.update out v (readStoredFirstPosition tour ht table v).val)
    simp only [materializeFirstPositions,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      readStoredFirstPosition_cost,List.length_cons]
    omega

/-- A total first-position table is produced from actual optional entries,
without choosing occurrence witnesses from a membership proof. -/
def buildStoredFirstPositionTable {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size) :
    Comp (Fin n→Fin tour.size) :=
  Comp.bind (buildStoredFirstOccurrences tour) fun table=>
    materializeFirstPositions tour ht table (List.finRange n) (fun _=>⟨0,ht⟩)

theorem buildStoredFirstPositionTable_correct {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size)
    (hcover:∀v:Fin n,v∈tour.toList) (v:Fin n) :
    tour[((buildStoredFirstPositionTable tour ht).val v).val]=v := by
  obtain ⟨p,hp,he⟩:=buildStoredFirstOccurrences_covered tour v (hcover v)
  simp only [buildStoredFirstPositionTable,Comp.bind_val',materializeFirstPositions_val,
    List.mem_finRange,↓reduceIte,hp,Option.getD_some]
  exact he

theorem buildStoredFirstPositionTable_cost {n:ℕ} (tour:Array (Fin n)) (ht:0<tour.size) :
    (buildStoredFirstPositionTable tour ht).cost≤5*n+4*tour.size := by
  have hr:=buildStoredFirstOccurrences_cost tour
  have ht':=materializeFirstPositions_cost tour ht (buildStoredFirstOccurrences tour).val
    (List.finRange n) (fun _=>⟨0,ht⟩)
  simp only [List.length_finRange] at ht'
  simp only [buildStoredFirstPositionTable,Comp.bind_cost']
  omega

end SSSP.Primitives
