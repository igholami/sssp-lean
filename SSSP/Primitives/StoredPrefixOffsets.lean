import SSSP.Model.CostModel
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! One read, one word addition, and one cached write per row. Prefix sums in
the specification are erased and are never recomputed by the builder. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
variable {B : ℕ}

def storedPrefixOffsetsLoop (sizes : Fin B → ℕ) :
    List (Fin B) → ℕ → (Fin B → ℕ) → Comp (ℕ × (Fin B → ℕ))
  | [],offset,table => Comp.pure (offset,table)
  | b::bs,offset,table =>
    Comp.bind (Comp.emit .arrayRead (sizes b)) fun length =>
    Comp.bind (Comp.emit .wordAdd (offset+length)) fun next =>
    Comp.bind (Comp.emit .arrayWrite (Function.update table b offset)) fun updated =>
      storedPrefixOffsetsLoop sizes bs next updated

theorem storedPrefixOffsetsLoop_cost (sizes : Fin B → ℕ) (xs : List (Fin B))
    (offset : ℕ) (table : Fin B → ℕ) :
    (storedPrefixOffsetsLoop sizes xs offset table).cost=3*xs.length := by
  induction xs generalizing offset table with
  | nil => rfl
  | cons b bs ih =>
    rw [storedPrefixOffsetsLoop]
    simp only [Comp.bind_cost',Comp.emit_cost]
    rw [ih]
    simp only [List.length_cons]
    omega

theorem storedPrefixOffsetsLoop_outside (sizes : Fin B → ℕ) (xs : List (Fin B))
    (offset : ℕ) (table : Fin B → ℕ) (b : Fin B) (hb : b∉xs) :
    (storedPrefixOffsetsLoop sizes xs offset table).val.2 b=table b := by
  induction xs generalizing offset table with
  | nil => rfl
  | cons a rest ih =>
    have hne : b≠a := fun h => hb (h ▸ List.mem_cons_self)
    have hrest : b∉rest := fun h => hb (List.mem_cons_of_mem a h)
    rw [storedPrefixOffsetsLoop]
    simp only [Comp.bind_val',Comp.emit_val]
    rw [ih _ _ hrest,Function.update_of_ne hne]

theorem storedPrefixOffsetsLoop_at (sizes : Fin B → ℕ) (xs : List (Fin B)) (hnd : xs.Nodup)
    (offset : ℕ) (table : Fin B → ℕ) (j : ℕ) (hj : j<xs.length) :
    (storedPrefixOffsetsLoop sizes xs offset table).val.2 xs[j]=
      offset+((xs.take j).map sizes).sum := by
  induction xs generalizing offset table j with
  | nil => simp only [List.length_nil] at hj;omega
  | cons a rest ih =>
    rw [storedPrefixOffsetsLoop]
    simp only [Comp.bind_val',Comp.emit_val]
    cases j with
    | zero =>
      simp only [List.take_zero,List.map_nil,List.sum_nil,Nat.add_zero,List.getElem_cons_zero]
      rw [storedPrefixOffsetsLoop_outside sizes rest _ _ a (List.nodup_cons.mp hnd).1,Function.update_self]
    | succ j =>
      have hlt : j<rest.length := by simp only [List.length_cons] at hj;omega
      have h := ih hnd.of_cons (offset+sizes a) (Function.update table a offset) j hlt
      simpa only [List.getElem_cons_succ,List.take_succ_cons,List.map_cons,List.sum_cons,Nat.add_assoc] using h

def buildStoredPrefixOffsets (sizes : Fin B → ℕ) : Comp (Fin B → ℕ) :=
  Comp.bind (Comp.emitN .arrayWrite B (fun _ : Fin B => 0)) fun initial =>
  Comp.bind (storedPrefixOffsetsLoop sizes (List.finRange B) 0 initial) fun result =>
    Comp.pure result.2

theorem buildStoredPrefixOffsets_val (sizes : Fin B → ℕ) (b : Fin B) :
    (buildStoredPrefixOffsets sizes).val b=((List.finRange B).take b.val |>.map sizes).sum := by
  unfold buildStoredPrefixOffsets
  simp only [Comp.bind_val',Comp.emitN_val,Comp.pure_val]
  have h := storedPrefixOffsetsLoop_at sizes (List.finRange B) (List.nodup_finRange B)
    0 (fun _ =>0) b.val (by simpa only [List.length_finRange] using b.isLt)
  simpa using h

theorem buildStoredPrefixOffsets_cost (sizes : Fin B → ℕ) :
    (buildStoredPrefixOffsets sizes).cost=4*B := by
  unfold buildStoredPrefixOffsets
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.pure_cost,add_zero]
  rw [storedPrefixOffsetsLoop_cost,List.length_finRange]
  omega

end SSSP.Primitives
