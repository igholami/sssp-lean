import SSSP.Primitives.WordClog
import SSSP.Primitives.WordMultiply
import SSSP.Model.ControlPrimitives

/-! Counted dyadic-layout and arena-size parameters. Native powers and products
occur in the specifications only; construction consumes the returned word
logarithm, shifts, and shift/add multiplication result.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure SFMLayoutParameters (k : ℕ) where
  height : ℕ
  fuel : ℕ
  padded : ℕ
  nodes : ℕ
  descriptorCapacity : ℕ
  scalarCapacity : ℕ
  height_eq : height = Nat.clog 2 k
  fuel_eq : fuel = height+1
  padded_eq : padded = 2 ^ height
  nodes_eq : nodes = 2 * padded - 1
  descriptorCapacity_eq : descriptorCapacity = 4 * k * (height + 1)
  scalarCapacity_eq : scalarCapacity = 128 * k * (height + 1) + 128

noncomputable def buildSFMLayoutParameters (k : ℕ) : Comp (SFMLayoutParameters k) := by
  let height := Comp.invoke fun _ => wordClog k
  let padded := Comp.emit .wordShift (1 <<< height.val)
  let twice := Comp.emit .wordShift (padded.val <<< 1)
  let nodes := Comp.wordSub twice.val 1
  let levels := Comp.wordAdd height.val 1
  let product := Comp.invoke fun _ => wordMultiply k levels.val
  let descriptor := Comp.emit .wordShift (product.val <<< 2)
  let scalar := Comp.emit .wordShift (product.val <<< 7)
  let capacity := Comp.wordAdd scalar.val 128
  have hh : height.val = Nat.clog 2 k := wordClog_correct k
  have hp : padded.val = 2 ^ height.val := Nat.one_shiftLeft _
  have hn : nodes.val = 2 * padded.val - 1 := by
    simp only [nodes, twice, Comp.wordSub_val, Comp.emit_val, Nat.shiftLeft_eq]
    omega
  have hproduct : product.val = k * (height.val + 1) := by
    change (wordMultiply k (Comp.wordAdd height.val 1).val).val = _
    rw [wordMultiply_val, Comp.wordAdd_val]
  have hd : descriptor.val = 4 * k * (height.val + 1) := by
    simp only [descriptor, Comp.emit_val, Nat.shiftLeft_eq, hproduct]
    ring
  have hc : capacity.val = 128 * k * (height.val + 1) + 128 := by
    simp only [capacity, scalar, Comp.wordAdd_val, Comp.emit_val, Nat.shiftLeft_eq, hproduct]
    ring
  exact {
    val := ⟨height.val, levels.val, padded.val, nodes.val, descriptor.val, capacity.val, hh, rfl, hp, hn, hd, hc⟩
    trace := height.trace ++ padded.trace ++ twice.trace ++ nodes.trace ++ levels.trace ++
      product.trace ++ descriptor.trace ++ scalar.trace ++ capacity.trace }

theorem buildSFMLayoutParameters_cost (k : ℕ) :
    (buildSFMLayoutParameters k).cost = (wordClog k).cost +
      (wordMultiply k (Nat.clog 2 k + 1)).cost + 9 := by
  simp only [buildSFMLayoutParameters, Comp.cost, List.length_append,
    Comp.invoke_trace, List.length_cons, List.length_nil, Comp.emit,
    Comp.wordAdd, Comp.wordSub]
  simp only [Comp.invoke_val, wordClog_correct, Comp.wordAdd_val]
  omega

namespace SFMLayoutParameters

theorem height_linear {k : ℕ} (parameters : SFMLayoutParameters k) : parameters.height ≤ k := by
  rw [parameters.height_eq]
  apply Nat.clog_le_of_le_pow
  exact Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))

theorem padded_linear {k : ℕ} (parameters : SFMLayoutParameters k) (hk : 0 < k) :
    k ≤ parameters.padded ∧ parameters.padded ≤ 2 * k := by
  rw [parameters.padded_eq, parameters.height_eq]
  refine ⟨Nat.le_pow_clog (by decide) k, ?_⟩
  by_cases hk1 : k ≤ 1
  · have he : k = 1 := by omega
    simp [he]
  · have hgt : 1 < k := by omega
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hgt
    have hh := Nat.clog_pos (by decide : 1 < 2) hgt
    cases he : Nat.clog 2 k with
    | zero => omega
    | succ height =>
      simp only [he, Nat.pred_succ] at hp
      simp only [pow_succ]
      omega

theorem node_count_linear {k : ℕ} (parameters : SFMLayoutParameters k) (hk : 0 < k) :
    parameters.nodes ≤ 4 * k := by
  have hp := (parameters.padded_linear hk).2
  rw [parameters.nodes_eq]
  omega

theorem arena_polynomial {k : ℕ} (parameters : SFMLayoutParameters k) :
    parameters.descriptorCapacity ≤ 4 * k * (k + 1) ∧
      parameters.scalarCapacity ≤ 256 * (k + 1) ^ 2 := by
  have hh := parameters.height_linear
  rw [parameters.descriptorCapacity_eq, parameters.scalarCapacity_eq]
  constructor
  · exact Nat.mul_le_mul_left (4 * k) (Nat.add_le_add_right hh 1)
  · nlinarith [Nat.mul_le_mul_left (128 * k) (Nat.add_le_add_right hh 1)]

end SFMLayoutParameters
end SSSP.Primitives
