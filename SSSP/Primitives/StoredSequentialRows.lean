import SSSP.Model.CostModel
import Mathlib.Tactic

/-! A sequential row producer writes every row into one allocated table.
The growing function is used only as the correctness reference. -/
set_option autoImplicit false
set_option maxRecDepth 10000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {α : Type} {n : ℕ}

def sequentialRowsReference (initial : Comp α) (step : Fin n → α → Comp α) :
    ∀ k : ℕ, k≤n → Comp (Fin (k+1) → α)
  | 0,_ => ⟨fun _ => initial.val,initial.trace⟩
  | k+1,hk =>
    Comp.bind (sequentialRowsReference initial step k (by omega)) fun prev =>
    Comp.bind (step ⟨k,hk⟩ (prev ⟨k,by omega⟩)) fun row =>
    Comp.pure fun r => if hr : r.val<k+1 then prev ⟨r.val,hr⟩ else row

def fillStoredSequentialRows (initial : Comp α) (step : Fin n → α → Comp α) :
    ∀ k : ℕ, k≤n → Comp ((Fin (n+1) → Option α) × α)
  | 0,_ =>
    Comp.bind (Comp.emitN .arrayWrite (n+1) (fun _ : Fin (n+1) => (none : Option α))) fun table =>
    Comp.bind initial fun row =>
    Comp.emit .arrayWrite (Function.update table 0 (some row),row)
  | k+1,hk =>
    Comp.bind (fillStoredSequentialRows initial step k (by omega)) fun prev =>
    Comp.bind (step ⟨k,hk⟩ prev.2) fun row =>
    Comp.emit .arrayWrite (Function.update prev.1 ⟨k+1,by omega⟩ (some row),row)

def readSequentialPrefix (fallback : α) (table : Fin (n+1) → Option α)
    (k : ℕ) (hk : k≤n) : Fin (k+1) → α :=
  fun r => (table ⟨r.val,by have := r.isLt;omega⟩).getD fallback

def buildStoredSequentialRows (initial : Comp α) (step : Fin n → α → Comp α) :
    Comp (Fin (n+1) → α) :=
  Comp.bind (fillStoredSequentialRows initial step n (le_refl n)) fun result =>
    Comp.pure (readSequentialPrefix result.2 result.1 n (le_refl n))

private theorem readSequentialPrefix_update (fallback : α) (table : Fin (n+1) → Option α)
    (row : α) (k : ℕ) (hk : k+1≤n) :
    readSequentialPrefix fallback (Function.update table ⟨k+1,by omega⟩ (some row)) (k+1) hk =
      fun r => if hr : r.val<k+1 then
        readSequentialPrefix fallback table k (by omega) ⟨r.val,hr⟩ else row := by
  funext r
  by_cases hr : r.val<k+1
  · have hne : (⟨r.val,by have := r.isLt;omega⟩ : Fin (n+1))≠⟨k+1,by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      change r.val=k+1 at hv
      omega
    simp only [readSequentialPrefix,hr,↓reduceDIte,Function.update_of_ne hne]
  · have he : (⟨r.val,by have := r.isLt;omega⟩ : Fin (n+1))=⟨k+1,by omega⟩ := by
      apply Fin.ext
      change r.val=k+1
      have := r.isLt
      omega
    simp only [readSequentialPrefix,he,Function.update_self,Option.getD_some,hr,↓reduceDIte]

theorem fillStoredSequentialRows_spec (initial : Comp α) (step : Fin n → α → Comp α) :
    ∀ k (hk : k≤n),
      (∀ fallback,readSequentialPrefix fallback (fillStoredSequentialRows initial step k hk).val.1 k hk =
        (sequentialRowsReference initial step k hk).val) ∧
      (fillStoredSequentialRows initial step k hk).val.2=
        (sequentialRowsReference initial step k hk).val ⟨k,by omega⟩ ∧
      (fillStoredSequentialRows initial step k hk).cost=
        (sequentialRowsReference initial step k hk).cost+(n+1)+(k+1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    constructor
    · intro fallback
      funext r
      have he : (⟨r.val,by have := r.isLt;omega⟩ : Fin (n+1))=0 := by
        apply Fin.ext
        change r.val=0
        have := r.isLt
        omega
      simp only [fillStoredSequentialRows,sequentialRowsReference,Comp.bind_val',Comp.emitN_val,Comp.emit_val,
        readSequentialPrefix,he,Function.update_self,Option.getD_some]
    · constructor
      · rfl
      · change (fillStoredSequentialRows initial step 0 hk).cost=initial.cost+(n+1)+1
        rw [fillStoredSequentialRows]
        simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost]
        omega
  | succ k ih =>
    intro hk
    have old := ih (by omega)
    constructor
    · intro fallback
      rw [fillStoredSequentialRows,sequentialRowsReference]
      simp only [Comp.bind_val',Comp.emit_val,Comp.pure_val]
      rw [old.2.1,readSequentialPrefix_update]
      simp_rw [old.1 fallback]
    · constructor
      · rw [fillStoredSequentialRows,sequentialRowsReference]
        simp only [Comp.bind_val',Comp.emit_val,Comp.pure_val]
        rw [old.2.1]
        simp only [show ¬k+1<k+1 by omega,↓reduceDIte]
      · rw [fillStoredSequentialRows,sequentialRowsReference]
        simp only [Comp.bind_cost',Comp.emit_cost,Comp.pure_cost,add_zero]
        rw [old.2.1,old.2.2]
        omega

theorem buildStoredSequentialRows_val (initial : Comp α) (step : Fin n → α → Comp α) :
    (buildStoredSequentialRows initial step).val=(sequentialRowsReference initial step n (le_refl n)).val := by
  exact (fillStoredSequentialRows_spec initial step n (le_refl n)).1 _

theorem buildStoredSequentialRows_cost (initial : Comp α) (step : Fin n → α → Comp α) :
    (buildStoredSequentialRows initial step).cost=
      (sequentialRowsReference initial step n (le_refl n)).cost+2*(n+1) := by
  unfold buildStoredSequentialRows
  simp only [Comp.bind_cost',Comp.pure_cost,add_zero]
  rw [(fillStoredSequentialRows_spec initial step n (le_refl n)).2.2]
  omega

end SSSP.Primitives
