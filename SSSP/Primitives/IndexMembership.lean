import SSSP.Model.CostModel
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def markIndexList {n : ℕ} : List (Fin n) → (Fin n → Bool) → Comp (Fin n → Bool)
  | [], flags => Comp.pure flags
  | i :: rest, flags => Comp.bind (Comp.emit .arrayWrite (Function.update flags i true)) fun next =>
    markIndexList rest next

@[simp] theorem markIndexList_val {n : ℕ} (indices : List (Fin n)) (flags : Fin n → Bool)
    (i : Fin n) : (markIndexList indices flags).val i = true ↔ i ∈ indices ∨ flags i = true := by
  induction indices generalizing flags with
  | nil => simp [markIndexList]
  | cons x rest ih =>
    simp only [markIndexList,Comp.bind_val',Comp.emit_val,ih,List.mem_cons]
    by_cases h : i = x
    · subst i; simp
    · simp [Function.update_of_ne h,h,or_assoc]

@[simp] theorem markIndexList_cost {n : ℕ} (indices : List (Fin n)) (flags : Fin n → Bool) :
    (markIndexList indices flags).cost = indices.length := by
  induction indices generalizing flags with
  | nil => rfl
  | cons i rest ih => simp [markIndexList,Comp.bind_cost',Comp.emit_cost,ih,Nat.add_comm]

def buildIndexMembership {n : ℕ} (indices : List (Fin n)) : Comp (Fin n → Bool) :=
  Comp.bind (Comp.emitN .arrayWrite n (fun _ => false)) fun flags => markIndexList indices flags

@[simp] theorem buildIndexMembership_val {n : ℕ} (indices : List (Fin n)) (i : Fin n) :
    (buildIndexMembership indices).val i = true ↔ i ∈ indices := by
  simp [buildIndexMembership,Comp.bind_val',Comp.emitN_val]

@[simp] theorem buildIndexMembership_cost {n : ℕ} (indices : List (Fin n)) :
    (buildIndexMembership indices).cost = n + indices.length := by
  simp [buildIndexMembership,Comp.bind_cost',Comp.emitN_cost]

/-- Pull back a stored Boolean membership table through a stored index array. -/
def pullIndexMembership {n m : ℕ} (original : Fin m → Fin n) (flags : Fin n → Bool) :
    List (Fin m) → (Fin m → Bool) → Comp (Fin m → Bool)
  | [], result => Comp.pure result
  | i :: rest, result => Comp.bind (Comp.emit .arrayRead (original i)) fun e =>
    Comp.bind (Comp.emit .arrayRead (flags e)) fun value =>
    Comp.bind (Comp.emit .arrayWrite (Function.update result i value)) fun next =>
      pullIndexMembership original flags rest next

@[simp] theorem pullIndexMembership_cost {n m : ℕ} (original : Fin m → Fin n)
    (flags : Fin n → Bool) (indices : List (Fin m)) (result : Fin m → Bool) :
    (pullIndexMembership original flags indices result).cost = 3 * indices.length := by
  induction indices generalizing result with
  | nil => rfl
  | cons i rest ih => simp [pullIndexMembership,Comp.bind_cost',Comp.emit_cost,ih,Nat.mul_add];omega

theorem pullIndexMembership_val {n m : ℕ} (original : Fin m → Fin n)
    (flags : Fin n → Bool) (indices : List (Fin m)) (result : Fin m → Bool)
    (hnd : indices.Nodup) (i : Fin m) :
    (pullIndexMembership original flags indices result).val i =
      if i ∈ indices then flags (original i) else result i := by
  induction indices generalizing result with
  | nil => simp [pullIndexMembership]
  | cons x rest ih =>
    obtain ⟨hx,hr⟩ := List.nodup_cons.mp hnd
    simp only [pullIndexMembership,Comp.bind_val',Comp.emit_val,ih _ hr,List.mem_cons]
    by_cases h : i = x
    · subst i; simp [hx]
    · simp [h,Function.update_of_ne h]

def buildPulledMembership {n m : ℕ} (original : Fin m → Fin n) (indices : List (Fin n)) :
    Comp (Fin m → Bool) :=
  Comp.bind (buildIndexMembership indices) fun flags =>
  Comp.bind (Comp.emitN .arrayWrite m (fun _ => false)) fun result =>
    pullIndexMembership original flags (List.finRange m) result

@[simp] theorem buildPulledMembership_val {n m : ℕ} (original : Fin m → Fin n)
    (indices : List (Fin n)) (i : Fin m) :
    (buildPulledMembership original indices).val i = true ↔ original i ∈ indices := by
  simp only [buildPulledMembership,Comp.bind_val',Comp.emitN_val]
  rw [pullIndexMembership_val _ _ _ _ (List.nodup_finRange _) i]
  simp

@[simp] theorem buildPulledMembership_cost {n m : ℕ} (original : Fin m → Fin n)
    (indices : List (Fin n)) :
    (buildPulledMembership original indices).cost = n + indices.length + 4 * m := by
  simp [buildPulledMembership,Comp.bind_cost',Comp.emitN_cost]
  omega
end SSSP.Primitives
