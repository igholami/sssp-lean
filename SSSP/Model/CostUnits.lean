import SSSP.Model.CostModel
import Mathlib.Tactic

/-! Mathematical cost-unit conversion for known external algorithms.
`roundCost` and the reference observation below are analysis devices; actual
executions must retain the original backend operation trace. A single scale
is chosen uniformly across input sizes by each external algorithm contract. -/
set_option autoImplicit false
namespace SSSP.Model

def roundCost (scale work : ℕ) : ℕ :=(work+scale-1)/scale

theorem cost_le_scaled_roundCost (scale work : ℕ) (positive : 0<scale) :
    work≤scale*roundCost scale work :=by
  unfold roundCost
  have remainder:=Nat.mod_lt (work+scale-1) positive
  have division:=Nat.mod_add_div (work+scale-1) scale
  omega

theorem roundCost_le (scale work budget : ℕ) (positive : 0<scale)
    (bound : work≤scale*budget) : roundCost scale work≤budget :=by
  unfold roundCost
  apply (Nat.div_le_iff_le_mul positive).mpr
  calc
    work+scale-1≤scale*budget+scale-1 :=Nat.sub_le_sub_right (Nat.add_le_add_right bound scale) 1
    _=budget*scale+scale-1 :=by rw [Nat.mul_comm scale budget]

theorem roundCost_amortized (scale work after before : ℕ) (positive : 0<scale)
    (bound : work+scale*after≤scale*before) : roundCost scale work+after≤before :=by
  have scaled : scale*after≤scale*before :=by omega
  have ordered : after≤before :=Nat.le_of_mul_le_mul_left scaled positive
  have product : scale*before=scale*(before-after)+scale*after :=by
    rw [←Nat.mul_add,Nat.sub_add_cancel ordered]
  have remaining : work≤scale*(before-after) :=by omega
  have rounded:=roundCost_le scale work (before-after) positive remaining
  omega

namespace Reference
/-- A normalized mathematical observation of one backend run. It preserves
values solely so existing normalized analysis lemmas can be reused. Its trace
is not the actual instruction trace and must never replace that trace in the
assembled instrumented implementation. -/
def costUnits {α : Type} (scale : ℕ) (run : Comp α) : Comp α :=
  ⟨run.val,List.replicate (roundCost scale run.cost) Op.wordBit⟩

@[simp] theorem costUnits_val {α : Type} (scale : ℕ) (run : Comp α) :
    (costUnits scale run).val=run.val :=rfl
@[simp] theorem costUnits_cost {α : Type} (scale : ℕ) (run : Comp α) :
    (costUnits scale run).cost=roundCost scale run.cost :=by simp only [costUnits,Comp.cost,List.length_replicate]

theorem actual_cost_le {α : Type} (scale : ℕ) (run : Comp α) (positive : 0<scale) :
    run.cost≤scale*(costUnits scale run).cost :=by
  rw [costUnits_cost]
  exact cost_le_scaled_roundCost scale run.cost positive
end Reference
end SSSP.Model
