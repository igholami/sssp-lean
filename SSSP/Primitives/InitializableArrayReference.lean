import SSSP.Model.CostModel
import Mathlib.Data.Fin.Basic

/-! One-unit mathematical interface used by the existing normalized growth
analysis. Actual word-array executions may contain multiple primitive word,
array and control instructions; their uniform scale is kept separately. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure InitializableArrayRouting (n m : ℕ) where
  State : Type
  read : State → Fin n → Comp (Option (Fin m))
  write : State → Fin n → Option (Fin m) → Comp State
  create : Comp State
  read_trace : ∀s i,(read s i).trace=[Op.arrayRead]
  write_trace : ∀s i value,(write s i value).trace=[Op.arrayWrite]
  create_trace : create.trace=[Op.arrayWrite]
  create_read : ∀i,(read create.val i).val=none
  write_read : ∀s i value j,(read (write s i value).val j).val=
    if j=i then value else (read s j).val

end SSSP.Primitives
