import SSSP.Primitives.BucketConstruction

/-! Group all state IDs once, then retain the per-block member arrays. Array
initialization is global; it is not repeated over the full state space for each
block. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

def copyRuntimeMembers {α : Type} : List α → Array α → Comp (Array α)
  | [], out => Comp.pure out
  | x::xs, out => Comp.bind (Comp.emit .arrayWrite (out.push x)) fun next =>
      copyRuntimeMembers xs next

theorem copyRuntimeMembers_val {α : Type} (xs : List α) (out : Array α) :
    (copyRuntimeMembers xs out).val.toList = out.toList++xs := by
  induction xs generalizing out with
  | nil => simp [copyRuntimeMembers]
  | cons x xs ih => simp [copyRuntimeMembers,Comp.bind_val',Comp.emit_val,ih,List.append_assoc]

theorem copyRuntimeMembers_cost {α : Type} (xs : List α) (out : Array α) :
    (copyRuntimeMembers xs out).cost = xs.length := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => simp [copyRuntimeMembers,Comp.bind_cost',Comp.emit_cost,ih,Nat.add_comm]

def populateRuntimeMemberArrays {n b : ℕ} (buckets : Fin b → List (Fin n)) :
    List (Fin b) → (Fin b → Array (Fin n)) → Comp (Fin b → Array (Fin n))
  | [], cache => Comp.pure cache
  | B::rest, cache =>
    Comp.bind (Comp.emit .arrayRead (buckets B)) fun members =>
    Comp.bind (copyRuntimeMembers members #[]) fun copied =>
    Comp.bind (Comp.emit .arrayWrite (Function.update cache B copied)) fun next =>
      populateRuntimeMemberArrays buckets rest next

theorem populateRuntimeMemberArrays_val {n b : ℕ} (buckets : Fin b → List (Fin n))
    (todo : List (Fin b)) (cache : Fin b → Array (Fin n)) (B : Fin b) :
    ((populateRuntimeMemberArrays buckets todo cache).val B).toList =
      if B∈todo then buckets B else (cache B).toList := by
  induction todo generalizing cache with
  | nil => simp [populateRuntimeMemberArrays]
  | cons C rest ih =>
    simp only [populateRuntimeMemberArrays,Comp.bind_val',Comp.emit_val,ih]
    by_cases hr : B∈rest
    · simp only [hr,List.mem_cons,or_true,ite_true]
    · simp only [hr,List.mem_cons,or_false,ite_false]
      by_cases he : B=C
      · subst C
        simp only [Function.update_self,copyRuntimeMembers_val,Array.toList_empty,List.nil_append,ite_true]
      · simp only [he,ite_false,Function.update_of_ne he]

theorem populateRuntimeMemberArrays_cost {n b : ℕ} (buckets : Fin b → List (Fin n))
    (todo : List (Fin b)) (cache : Fin b → Array (Fin n)) :
    (populateRuntimeMemberArrays buckets todo cache).cost =
      2*todo.length + (todo.map (fun B => (buckets B).length)).sum := by
  induction todo generalizing cache with
  | nil => rfl
  | cons C rest ih =>
    simp only [populateRuntimeMemberArrays,Comp.bind_cost',Comp.bind_val',Comp.emit_val,
      Comp.emit_cost,copyRuntimeMembers_cost,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

def buildRuntimeMemberArrays {n b : ℕ} (block : Fin n → Fin b) : Comp (Fin b → Array (Fin n)) :=
  Comp.bind (buildBuckets block id (List.finRange n)) fun buckets =>
  Comp.bind (Comp.emitN .arrayWrite b (fun _ => #[])) fun initial =>
    populateRuntimeMemberArrays buckets (List.finRange b) initial

theorem buildRuntimeMemberArrays_val {n b : ℕ} (block : Fin n → Fin b) (B : Fin b) :
    ((buildRuntimeMemberArrays block).val B).toList =
      (List.finRange n).filter (fun v => decide (block v=B)) := by
  simp only [buildRuntimeMemberArrays,Comp.bind_val',Comp.emitN_val,populateRuntimeMemberArrays_val,
    List.mem_finRange,ite_true,buildBuckets_val,List.map_id]

theorem buildRuntimeMemberArrays_mem {n b : ℕ} (block : Fin n → Fin b) (B : Fin b) (v : Fin n) :
    v∈((buildRuntimeMemberArrays block).val B).toList ↔ block v=B := by
  rw [buildRuntimeMemberArrays_val]
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

theorem buildRuntimeMemberArrays_cost {n b : ℕ} (block : Fin n → Fin b) :
    (buildRuntimeMemberArrays block).cost = 5*n+4*b := by
  have he := bucket_sum_length block id (List.finRange n)
  simp only [buildRuntimeMemberArrays,Comp.bind_cost',Comp.bind_val',Comp.emitN_val,Comp.emitN_cost,
    buildBuckets_cost,List.length_finRange,populateRuntimeMemberArrays_cost]
  have he' : ((List.finRange b).map (fun B =>
      ((buildBuckets block id (List.finRange n)).val B).length)).sum = n := by
    rw [← List.ofFn_eq_map,List.sum_ofFn]
    simp only [buildBuckets_val]
    simpa only [List.length_finRange] using he
  rw [he']
  omega

end SSSP.Local
