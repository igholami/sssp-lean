import SSSP.Model.CostModel
import Mathlib.Data.Fintype.Basic

namespace SSSP.Primitives
open SSSP.Model

/-- Build marker-indexed record lists by a single traversal of activation records. -/
def buildBuckets {α β : Type} {n : ℕ} (src : α → Fin n) (dst : α → β) :
    List α → Comp (Fin n → List β)
  | [] => Comp.emitN .arrayWrite n (fun _ => [])
  | e :: rest =>
    Comp.bind (buildBuckets src dst rest) fun adj =>
    Comp.bind (Comp.emit .arrayRead (src e)) fun x =>
    Comp.bind (Comp.emit .arrayRead (dst e)) fun y =>
    Comp.bind (Comp.emit .arrayRead (adj x)) fun old =>
      Comp.emit .arrayWrite (Function.update adj x (y :: old))

theorem buildBuckets_val {α β : Type} {n : ℕ} (src : α → Fin n) (dst : α → β)
    (edges : List α) (z : Fin n) :
    (buildBuckets src dst edges).val z =
      (edges.filter (fun e => decide (src e = z))).map dst := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [buildBuckets, Comp.bind_val', Comp.emit_val]
    by_cases hz : z = src e
    · subst z
      simp [ih]
    · simp [Function.update_of_ne hz, Ne.symm hz, ih]

theorem buildBuckets_cost {α β : Type} {n : ℕ} (src : α → Fin n) (dst : α → β)
    (edges : List α) : (buildBuckets src dst edges).cost = n + 4 * edges.length := by
  induction edges with
  | nil => simp [buildBuckets, Comp.emitN_cost]
  | cons e rest ih =>
    simp only [buildBuckets, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

theorem bucket_sum_length {α β : Type} {n : ℕ} (src : α → Fin n) (dst : α → β)
    (edges : List α) :
    (∑ z : Fin n, ((edges.filter (fun e => decide (src e = z))).map dst).length) = edges.length := by
  induction edges with
  | nil => simp
  | cons e rest ih =>
    have heq : ∀ z : Fin n,
        (((e :: rest).filter (fun a => decide (src a = z))).map dst).length =
        (if src e = z then 1 else 0) + ((rest.filter (fun a => decide (src a = z))).map dst).length := by
      intro z
      by_cases hz : src e = z <;> simp [hz, Nat.add_comm]
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ih]
    simp [Nat.add_comm]

theorem buildBuckets_mem {α β : Type} {n : ℕ} (src : α → Fin n) (dst : α → β)
    (edges : List α) (x : Fin n) (y : β) :
    y ∈ (buildBuckets src dst edges).val x ↔
      ∃ e ∈ edges, src e = x ∧ dst e = y := by
  rw [buildBuckets_val]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, hx⟩, hy⟩
    exact ⟨e, he, hx, hy⟩
  · rintro ⟨e, he, hx, hy⟩
    exact ⟨e, ⟨he, hx⟩, hy⟩


end SSSP.Primitives
