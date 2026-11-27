import SSSP.Model.ControlPrimitives

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- The register contains `2^shift` times its mathematical value. Denotation is
proof-only; executable operations below inspect only `stored`. -/
structure DyadicRegister (shift : ℕ) where
  stored : ℝ

namespace DyadicRegister

noncomputable def denote {shift : ℕ} (x : DyadicRegister shift) : ℝ := x.stored / (2 : ℝ) ^ shift

theorem scale_pos (shift : ℕ) : 0 < (2 : ℝ) ^ shift := by positivity

@[inline] noncomputable def encode (shift : ℕ) (value : ℝ) : Comp (DyadicRegister shift) :=
  Comp.bind (Comp.invoke fun _=>Comp.doubleReal shift value) fun register => Comp.pure ⟨register⟩

@[simp] theorem encode_denote (shift : ℕ) (value : ℝ) :
    (encode shift value).val.denote = value := by
  simp [encode,denote,Comp.bind_val',Comp.pure_val,Comp.invoke_val,Comp.doubleReal_val,
    ne_of_gt (scale_pos shift)]

@[simp] theorem encode_cost (shift : ℕ) (value : ℝ) : (encode shift value).cost = 5*shift+3 := by
  simp [encode,Comp.bind_cost',Comp.invoke_cost,Comp.pure_cost,Comp.doubleReal_cost]
  omega

/-- Copy an already scaled register, such as the minimum radius used as the
backing of a grid point whose denotation is `minimum / 128`. -/
@[inline] noncomputable def copyBacking (shift : ℕ) (register : ℝ) : Comp (DyadicRegister shift) :=
  Comp.bind (Comp.emit .realCopy register) fun stored => Comp.pure ⟨stored⟩

@[simp] theorem copyBacking_denote (shift : ℕ) (register : ℝ) :
    (copyBacking shift register).val.denote = register / (2 : ℝ) ^ shift := rfl

@[simp] theorem copyBacking_cost (shift : ℕ) (register : ℝ) :
    (copyBacking shift register).cost = 1 := rfl

@[inline] noncomputable def add {shift : ℕ} (a b : DyadicRegister shift) : Comp (DyadicRegister shift) :=
  Comp.bind (Comp.realAdd a.stored b.stored) fun stored => Comp.pure ⟨stored⟩

@[simp] theorem add_denote {shift : ℕ} (a b : DyadicRegister shift) :
    (add a b).val.denote = a.denote + b.denote := by
  simp [add,denote,Comp.bind_val',Comp.realAdd_val,Comp.pure_val,add_div]

@[simp] theorem add_cost {shift : ℕ} (a b : DyadicRegister shift) : (add a b).cost = 1 := by
  simp [add,Comp.bind_cost',Comp.realAdd_cost,Comp.pure_cost]

@[inline] noncomputable def le {shift : ℕ} (a b : DyadicRegister shift) : Comp Bool :=
  Comp.realLe a.stored b.stored

@[simp] theorem le_val {shift : ℕ} (a b : DyadicRegister shift) :
    (le a b).val = true ↔ a.denote ≤ b.denote := by
  simp only [le,Comp.realLe,Comp.emit_val,decide_eq_true_eq,denote]
  exact (div_le_div_iff_of_pos_right (scale_pos shift)).symm

@[simp] theorem le_cost {shift : ℕ} (a b : DyadicRegister shift) : (le a b).cost = 1 := by
  exact Comp.realLe_cost _ _

@[inline] noncomputable def lt {shift : ℕ} (a b : DyadicRegister shift) : Comp Bool :=
  Comp.realLt a.stored b.stored

@[simp] theorem lt_val {shift : ℕ} (a b : DyadicRegister shift) :
    (lt a b).val = true ↔ a.denote < b.denote := by
  simp only [lt,Comp.realLt,Comp.emit_val,decide_eq_true_eq,denote]
  exact (div_lt_div_iff_of_pos_right (scale_pos shift)).symm

@[simp] theorem lt_cost {shift : ℕ} (a b : DyadicRegister shift) : (lt a b).cost = 1 := by
  rfl

@[inline] noncomputable def double {shift : ℕ} (a : DyadicRegister shift) : Comp (DyadicRegister shift) := add a a

@[simp] theorem double_denote {shift : ℕ} (a : DyadicRegister shift) :
    (double a).val.denote = 2 * a.denote := by simp [double,two_mul]

@[simp] theorem double_cost {shift : ℕ} (a : DyadicRegister shift) : (double a).cost = 1 := add_cost _ _

end DyadicRegister
end SSSP.Primitives
