import SSSP.Model.CertifiedBind

/-! Primitive blocks for explicit control and bounded-word accounting.
The small blocks are inlined. `invoke` is for retained algorithm-level calls;
monadic sequencing itself is not another runtime subroutine call.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Model.Comp
variable {α : Type}

@[inline] def branchValue (value : α) : Comp α := emit .branch value
@[simp] theorem branchValue_val (value : α) : (branchValue value).val = value := rfl
@[simp] theorem branchValue_cost (value : α) : (branchValue value).cost = 1 := rfl

def invoke (routine : Unit → Comp α) : Comp α :=
  bind (emit .call ()) fun _ => routine ()
@[simp] theorem invoke_val (routine : Unit → Comp α) :
    (invoke routine).val = (routine ()).val := rfl
@[simp] theorem invoke_cost (routine : Unit → Comp α) :
    (invoke routine).cost = 1 + (routine ()).cost := by
  simp [invoke, bind_cost']
@[simp] theorem invoke_trace (routine : Unit → Comp α) :
    (invoke routine).trace = [.call] ++ (routine ()).trace := rfl

@[inline] def wordAdd (a b : ℕ) : Comp ℕ := emit .wordAdd (a+b)
@[inline] def wordSub (a b : ℕ) : Comp ℕ := emit .wordSub (a-b)
@[inline] def wordEq (a b : ℕ) : Comp Bool := emit .wordCmp (decide (a=b))
@[inline] def wordLe (a b : ℕ) : Comp Bool := emit .wordCmp (decide (a≤b))
@[inline] def wordLt (a b : ℕ) : Comp Bool := emit .wordCmp (decide (a<b))
@[inline] def wordShiftLeft (a amount : ℕ) : Comp ℕ := emit .wordShift (a <<< amount)
@[inline] def wordShiftRight (a amount : ℕ) : Comp ℕ := emit .wordShift (a >>> amount)

@[simp] theorem wordAdd_val (a b : ℕ) : (wordAdd a b).val=a+b := rfl
@[simp] theorem wordSub_val (a b : ℕ) : (wordSub a b).val=a-b := rfl
@[simp] theorem wordEq_val (a b : ℕ) : (wordEq a b).val=decide (a=b) := rfl
@[simp] theorem wordLe_val (a b : ℕ) : (wordLe a b).val=decide (a≤b) := rfl
@[simp] theorem wordLt_val (a b : ℕ) : (wordLt a b).val=decide (a<b) := rfl
@[simp] theorem wordAdd_cost (a b : ℕ) : (wordAdd a b).cost=1 := rfl
@[simp] theorem wordSub_cost (a b : ℕ) : (wordSub a b).cost=1 := rfl
@[simp] theorem wordEq_cost (a b : ℕ) : (wordEq a b).cost=1 := rfl
@[simp] theorem wordLe_cost (a b : ℕ) : (wordLe a b).cost=1 := rfl
@[simp] theorem wordLt_cost (a b : ℕ) : (wordLt a b).cost=1 := rfl

/-- Inline zero-counter guard: the returned Boolean is the actual result of
its word comparison and branch, with erased provenance for loop proofs. -/
@[inline] def wordZeroGuard (n : ℕ) : Comp {test : Bool // test=decide (n=0)} :=
  (wordEq n 0).bindCertified fun tested sameTest =>
  (branchValue tested).bindCertified fun selected sameSelected =>
    pure ⟨selected,by simpa only [branchValue_val,wordEq_val] using sameSelected.trans sameTest⟩

@[simp] theorem wordZeroGuard_val (n : ℕ) :
    (wordZeroGuard n).val.val=decide (n=0) := (wordZeroGuard n).val.property

@[simp] theorem wordZeroGuard_cost (n : ℕ) : (wordZeroGuard n).cost=2 :=by
  simp [wordZeroGuard,bindCertified_cost]

@[simp] theorem wordZeroGuard_trace (n : ℕ) :
    (wordZeroGuard n).trace=[.wordCmp,.branch] :=rfl

/-- Checked conversion of an already computed word to an array index. The
fallback is an existing valid index. The returned word is copied by adding zero. -/
def checkedIndex (limit value : ℕ) (fallback : Fin limit) : Comp (Fin limit) :=
  (emit .wordCmp (decide (value<limit))).bindCertified fun compared comparison =>
  (emit .branch compared).bindCertified fun selected selection =>
    if yes : selected=true then
      emit .wordAdd ⟨value+0,by
        have tested : decide (value<limit)=true :=by
          simpa only [emit_val] using comparison.symm.trans (selection.symm.trans yes)
        simpa only [Nat.add_zero] using of_decide_eq_true tested⟩
    else emit .wordAdd fallback

@[simp] theorem checkedIndex_val (limit value : ℕ) (fallback : Fin limit) :
    (checkedIndex limit value fallback).val=
      if h : value<limit then ⟨value,h⟩ else fallback := by
  by_cases h : value<limit <;> simp [checkedIndex,bindCertified,h]

@[simp] theorem checkedIndex_cost (limit value : ℕ) (fallback : Fin limit) :
    (checkedIndex limit value fallback).cost=3 := by
  by_cases h : value<limit <;> simp [checkedIndex,bindCertified,cost,bind,emit,h]

/-- Remove the artificial super-root from a returned vertex. Both the bounds
comparison and its dispatch are executed before the selected result is copied. -/
def removeSuperRoot {k : ℕ} (value : Fin (k+1)) : Comp (Option (Fin k)) :=
  (emit .wordCmp (decide (value.val<k))).bindCertified fun compared comparison =>
  (emit .branch compared).bindCertified fun selected selection =>
    if yes : selected=true then
      emit .wordAdd (some ⟨value.val+0,by
        have tested : decide (value.val<k)=true :=by
          simpa only [emit_val] using comparison.symm.trans (selection.symm.trans yes)
        simpa only [Nat.add_zero] using of_decide_eq_true tested⟩)
    else pure none

@[simp] theorem removeSuperRoot_val {k : ℕ} (value : Fin (k+1)) :
    (removeSuperRoot value).val=
      if h : value.val<k then some ⟨value.val,h⟩ else none := by
  by_cases h : value.val<k <;> simp [removeSuperRoot,bindCertified,h]

theorem removeSuperRoot_cost {k : ℕ} (value : Fin (k+1)) :
    (removeSuperRoot value).cost≤3 := by
  by_cases h : value.val<k <;> simp [removeSuperRoot,bindCertified,cost,bind,emit,h]

end SSSP.Model.Comp

namespace SSSP.Model
/-- An actual word value; range proofs are erased, not runtime truncations. -/
abbrev BoundedWord (bits : ℕ) := Fin (2^bits)

namespace BoundedWord
variable {bits : ℕ}

/-- Natural addition is valid only after proving its intermediate fits. -/
@[inline] def add (a b : BoundedWord bits) (fits : a.val+b.val<2^bits) :
    Comp (BoundedWord bits) := Comp.emit .wordAdd ⟨a.val+b.val,fits⟩
@[inline] def sub (a b : BoundedWord bits) : Comp (BoundedWord bits) :=
  Comp.emit .wordSub ⟨a.val-b.val,(Nat.sub_le _ _).trans_lt a.isLt⟩
@[inline] def shiftLeft (a : BoundedWord bits) (amount : ℕ)
    (fits : a.val <<< amount < 2^bits) : Comp (BoundedWord bits) :=
  Comp.emit .wordShift ⟨a.val <<< amount,fits⟩
@[inline] def shiftRight (a : BoundedWord bits) (amount : ℕ)
    (fits : a.val >>> amount < 2^bits) : Comp (BoundedWord bits) :=
  Comp.emit .wordShift ⟨a.val >>> amount,fits⟩

@[simp] theorem add_value (a b : BoundedWord bits) (fits) :
    (add a b fits).val.val=a.val+b.val := rfl
@[simp] theorem sub_value (a b : BoundedWord bits) :
    (sub a b).val.val=a.val-b.val := rfl
@[simp] theorem add_cost (a b : BoundedWord bits) (fits) :
    (add a b fits).cost=1 := rfl
@[simp] theorem sub_cost (a b : BoundedWord bits) : (sub a b).cost=1 := rfl
end BoundedWord
end SSSP.Model
