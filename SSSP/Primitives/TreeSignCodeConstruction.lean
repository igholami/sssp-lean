import SSSP.Primitives.TreeQueriesCore

/-! Construct sign-string block codes by indexed depth reads and word shifts. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def storedSignBit {n:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (left right:Fin tour.size) (position previous:ℕ) : Comp ℕ :=
  Comp.bind (Comp.emit .arrayRead tour[left.val]) fun lv=>
  Comp.bind (Comp.emit .arrayRead (F.depth lv)) fun ld=>
  Comp.bind (Comp.emit .arrayRead tour[right.val]) fun rv=>
  Comp.bind (Comp.emit .arrayRead (F.depth rv)) fun rd=>
  Comp.bind (Comp.emit .wordAdd (ld+1)) fun nextDepth=>
  Comp.bind (Comp.emit .wordCmp (decide (rd=nextDepth))) fun up=>
  Comp.bind (Comp.emit .wordShift (2^position)) fun bitValue=>
    Comp.emit .wordAdd (if up then previous+bitValue else previous)

@[simp] theorem storedSignBit_val {n:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (left right:Fin tour.size) (position previous:ℕ) :
    (storedSignBit F tour left right position previous).val=
      previous+(if F.depth tour[right.val]=F.depth tour[left.val]+1 then 2^position else 0) := by
  by_cases h:F.depth tour[right.val]=F.depth tour[left.val]+1 <;>
    simp [storedSignBit,Comp.bind_val',Comp.emit_val,h]

@[simp] theorem storedSignBit_cost {n:ℕ} (F:RootedForest n) (tour:Array (Fin n))
    (left right:Fin tour.size) (position previous:ℕ) :
    (storedSignBit F tour left right position previous).cost=8 := rfl

def storedSignMaskAux {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (start:ℕ) : ℕ→Comp ℕ
  | 0=>Comp.emit .wordAdd 0
  | count+1=>
    let previous:=storedSignMaskAux F tour start count
    let left:=Comp.emit .wordAdd (start+count)
    let right:=Comp.emit .wordAdd (left.val+1)
    let inside:=Comp.emit .wordCmp (decide (right.val<tour.size))
    let bit:=if hr:right.val<tour.size then
      storedSignBit F tour ⟨left.val,by dsimp only [right,Comp.emit_val] at hr;omega⟩
        ⟨right.val,hr⟩ count previous.val
      else Comp.pure previous.val
    {val:=bit.val,trace:=previous.trace++left.trace++right.trace++inside.trace++bit.trace}

theorem storedSignMaskAux_val {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (B b count:ℕ) :
    (storedSignMaskAux F tour (b*B) count).val=blockSignMaskAux F tour B b count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    simp only [storedSignMaskAux,Comp.emit_val]
    by_cases h:b*B+count+1<tour.size
    · simp only [h,↓reduceDIte,storedSignBit_val,ih]
      simp only [blockSignMaskAux,h,↓reduceDIte]
    · simp only [h,↓reduceDIte,Comp.pure_val,ih]
      simp [blockSignMaskAux,h]

theorem storedSignMaskAux_cost {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (start count:ℕ) :
    (storedSignMaskAux F tour start count).cost≤1+11*count := by
  induction count with
  | zero=>simp [storedSignMaskAux]
  | succ count ih=>
    unfold storedSignMaskAux
    simp only [Comp.cost,List.length_append,Comp.emit, List.length_cons,List.length_nil]
    change (storedSignMaskAux F tour start count).cost+1+1+1+
      (if hr:start+count+1<tour.size then
        storedSignBit F tour ⟨start+count,by omega⟩ ⟨start+count+1,hr⟩ count
          (storedSignMaskAux F tour start count).val
        else Comp.pure (storedSignMaskAux F tour start count).val).cost≤_
    split_ifs <;> simp only [storedSignBit_cost,Comp.pure_cost] <;> omega

def signCodePrefix {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (B blocks:ℕ) :
    (count:ℕ)→count≤blocks→Comp (ℕ×(Fin blocks→ℕ))
  | 0,_=>Comp.emitN .arrayWrite blocks (0,fun _=>0)
  | count+1,hc=>
    let previous:=signCodePrefix F tour B blocks count (by omega)
    let code:=storedSignMaskAux F tour previous.val.1 (B-1)
    let nextStart:=Comp.emit .wordAdd (previous.val.1+B)
    let stored:=Comp.emit .arrayWrite
      (Function.update previous.val.2 (⟨count,by omega⟩:Fin blocks) code.val)
    {val:=(nextStart.val,stored.val),trace:=previous.trace++code.trace++nextStart.trace++stored.trace}

theorem signCodePrefix_start {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (B blocks count:ℕ) (hc:count≤blocks) :
    (signCodePrefix F tour B blocks count hc).val.1=count*B := by
  induction count with
  | zero=>simp [signCodePrefix]
  | succ count ih=>
    simp only [signCodePrefix,Comp.emit_val,ih,Nat.add_mul,Nat.one_mul]

theorem signCodePrefix_correct {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (B blocks count:ℕ)
    (hc:count≤blocks) (b:Fin blocks) (hb:b.val<count) :
    (signCodePrefix F tour B blocks count hc).val.2 b=blockSignMask F tour B b.val := by
  induction count generalizing b with
  | zero=>omega
  | succ count ih=>
    simp only [signCodePrefix,Comp.emit_val]
    by_cases he:b.val=count
    · have hbe:b=(⟨count,by omega⟩:Fin blocks):=Fin.ext he
      rw [hbe,Function.update_self,signCodePrefix_start,storedSignMaskAux_val]
      rfl
    · have hne:b≠(⟨count,by omega⟩:Fin blocks):=fun hh=>he (congrArg Fin.val hh)
      rw [Function.update_of_ne hne]
      exact ih (by omega) b (by omega)

theorem signCodePrefix_cost {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (B blocks count:ℕ)
    (hc:count≤blocks) :
    (signCodePrefix F tour B blocks count hc).cost≤blocks+(3+11*(B-1))*count := by
  induction count with
  | zero=>simp [signCodePrefix]
  | succ count ih=>
    have hp:=ih (by omega)
    have hm:=storedSignMaskAux_cost F tour (signCodePrefix F tour B blocks count (by omega)).val.1 (B-1)
    unfold signCodePrefix
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    change (signCodePrefix F tour B blocks count (by omega)).cost+
      (storedSignMaskAux F tour (signCodePrefix F tour B blocks count (by omega)).val.1 (B-1)).cost+1+1≤_
    nlinarith

def buildStoredSignCodes {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (B blocks:ℕ) :
    Comp (Fin blocks→ℕ) :=
  Comp.bind (signCodePrefix F tour B blocks blocks (le_refl _)) fun pair=>Comp.pure pair.2

@[simp] theorem buildStoredSignCodes_val {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (B blocks:ℕ) (b:Fin blocks) :
    (buildStoredSignCodes F tour B blocks).val b=blockSignMask F tour B b.val :=
  signCodePrefix_correct F tour B blocks blocks (le_refl _) b b.isLt

theorem buildStoredSignCodes_cost {n:ℕ} (F:RootedForest n) (tour:Array (Fin n)) (B blocks:ℕ) :
    (buildStoredSignCodes F tour B blocks).cost≤(4+11*(B-1))*blocks := by
  have h:=signCodePrefix_cost F tour B blocks blocks (le_refl _)
  simp only [buildStoredSignCodes,Comp.bind_cost',Comp.pure_cost,Nat.add_zero]
  nlinarith

end SSSP.Primitives
