import SSSP.Model.ControlPrimitives

/-! Signed payload operations. Denotations are mathematical specifications;
none of these instructions converts a signed pair into a plain real register.
Primitive blocks are deliberately inlined; retained subroutine calls use invoke.
-/
set_option autoImplicit false
namespace SSSP.Model

/-- Proof/specification view of an optional signed payload; none is infinity. -/
def denoteWithTop (value : Option Comp.SignedReal) : WithTop ℝ :=
  match value with
  | none => ⊤
  | some pair => (pair.val : ℝ)

namespace Comp
@[inline] noncomputable def signedCopy (a : SignedReal) : Comp SignedReal :=
  bind (emit .realCopy a.1) fun p =>
  bind (emit .realCopy a.2) fun q => pure (p,q)

@[simp] theorem signedCopy_val (a : SignedReal) : (signedCopy a).val=a := rfl
@[simp] theorem signedCopy_cost (a : SignedReal) : (signedCopy a).cost=2 := rfl

@[inline] noncomputable def signedLt (a b : SignedReal) : Comp Bool :=
  bind (realAdd a.1 b.2) fun lhs =>
  bind (realAdd b.1 a.2) fun rhs => realLt lhs rhs

@[simp] theorem signedLt_cost (a b : SignedReal) : (signedLt a b).cost=3 := rfl
@[simp] theorem signedLt_val (a b : SignedReal) :
    (signedLt a b).val=true ↔ a.val<b.val := by
  change decide (a.1+b.2<b.1+a.2)=true ↔ a.1-a.2<b.1-b.2
  constructor
  · intro h
    have hp := of_decide_eq_true h
    linarith
  · intro h
    apply decide_eq_true
    linarith

@[inline] noncomputable def optionSignedLe (a b : Option SignedReal) : Comp Bool :=
  bind (branchValue a) fun left =>
  bind (branchValue b) fun right =>
    match left,right with
    | none,none => pure true
    | none,some _ => pure false
    | some _,none => pure true
    | some x,some y => signedLe x y

@[inline] noncomputable def optionSignedLt (a b : Option SignedReal) : Comp Bool :=
  bind (branchValue a) fun left =>
  bind (branchValue b) fun right =>
    match left,right with
    | none,_ => pure false
    | some _,none => pure true
    | some x,some y => signedLt x y

@[inline] noncomputable def optionSignedCopy (a : Option SignedReal) : Comp (Option SignedReal) :=
  bind (branchValue a) fun value =>
    match value with
    | none => emit .realInf none
    | some pair => bind (signedCopy pair) fun copy => pure (some copy)

@[simp] theorem optionSignedCopy_val (a : Option SignedReal) :
    (optionSignedCopy a).val=a := by
  cases a <;> simp [optionSignedCopy]

theorem optionSignedCopy_cost_le (a : Option SignedReal) :
    (optionSignedCopy a).cost≤3 := by
  cases a <;> simp [optionSignedCopy,bind_cost',emit_cost]

theorem optionSignedLe_cost_le (a b : Option SignedReal) :
    (optionSignedLe a b).cost≤5 := by
  cases a <;> cases b <;> simp [optionSignedLe,bind_cost',emit_cost,signedLe_cost]

theorem optionSignedLt_cost_le (a b : Option SignedReal) :
    (optionSignedLt a b).cost≤5 := by
  cases a <;> cases b <;> simp [optionSignedLt,bind_cost',emit_cost]

@[simp] theorem optionSignedLe_val (a b : Option SignedReal) :
    (optionSignedLe a b).val=true ↔ denoteWithTop a≤denoteWithTop b := by
  cases a <;> cases b <;>
    simp [optionSignedLe,denoteWithTop,signedLe_val]

@[simp] theorem optionSignedLt_val (a b : Option SignedReal) :
    (optionSignedLt a b).val=true ↔ denoteWithTop a<denoteWithTop b := by
  cases a <;> cases b <;>
    simp [optionSignedLt,denoteWithTop]
end Comp
end SSSP.Model
