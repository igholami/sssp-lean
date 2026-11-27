import SSSP.Primitives.BucketConstruction
import Mathlib.Data.List.Perm.Basic

/-! Actual stable bucket ordering: read each key and bucket head, prepend the
record pointer, then copy bucket lists in increasing bounded-key order. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def copyBucketList {α : Type} : List α → List α → Comp (List α)
  | [],tail =>Comp.pure tail
  | x::rest,tail =>Comp.bind (Comp.emit .arrayRead x) fun value =>
      Comp.bind (copyBucketList rest tail) fun copied =>
        Comp.emit .arrayWrite (value::copied)

@[simp] theorem copyBucketList_val {α : Type} (xs tail : List α) :
    (copyBucketList xs tail).val=xs++tail := by
  induction xs with
  | nil =>rfl
  | cons x rest ih =>simp only [copyBucketList,Comp.bind_val',Comp.emit_val,ih,List.cons_append]

@[simp] theorem copyBucketList_cost {α : Type} (xs tail : List α) :
    (copyBucketList xs tail).cost=2*xs.length := by
  induction xs with
  | nil =>rfl
  | cons x rest ih =>simp only [copyBucketList,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons];omega

noncomputable def gatherStoredBuckets {α : Type} {k : ℕ} (buckets : Fin k → List α) :
    List (Fin k) → Comp (List α)
  | [] =>Comp.pure []
  | key::rest =>Comp.bind (Comp.emit .arrayRead (buckets key)) fun bucket =>
      Comp.bind (gatherStoredBuckets buckets rest) (copyBucketList bucket)

@[simp] theorem gatherStoredBuckets_val {α : Type} {k : ℕ} (buckets : Fin k → List α)
    (keys : List (Fin k)) : (gatherStoredBuckets buckets keys).val=keys.flatMap buckets := by
  induction keys with
  | nil =>rfl
  | cons key rest ih =>simp only [gatherStoredBuckets,Comp.bind_val',Comp.emit_val,
      copyBucketList_val,ih,List.flatMap_cons]

@[simp] theorem gatherStoredBuckets_cost {α : Type} {k : ℕ} (buckets : Fin k → List α)
    (keys : List (Fin k)) : (gatherStoredBuckets buckets keys).cost=
      keys.length+2*(keys.map (fun key =>(buckets key).length)).sum := by
  induction keys with
  | nil =>rfl
  | cons key rest ih =>simp only [gatherStoredBuckets,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      copyBucketList_cost,ih,List.length_cons,List.map_cons,List.sum_cons];omega

noncomputable def storedBucketOrder {α : Type} {k : ℕ} (key : α → Fin k)
    (xs : List α) : Comp (List α) :=
  Comp.bind (buildBuckets key id xs) fun buckets =>gatherStoredBuckets buckets (List.finRange k)

@[simp] theorem storedBucketOrder_val {α : Type} {k : ℕ} (key : α → Fin k) (xs : List α) :
    (storedBucketOrder key xs).val=(List.finRange k).flatMap
      (fun j =>xs.filter (fun x =>decide (key x=j))) := by
  simp only [storedBucketOrder,Comp.bind_val',gatherStoredBuckets_val]
  congr 1
  funext j
  simp only [buildBuckets_val,List.map_id]

theorem storedBucketOrder_cost {α : Type} {k : ℕ} (key : α → Fin k) (xs : List α) :
    (storedBucketOrder key xs).cost=2*k+6*xs.length := by
  simp only [storedBucketOrder,Comp.bind_cost',buildBuckets_cost,gatherStoredBuckets_cost,
    List.length_finRange]
  have hs : ((List.finRange k).map (fun j =>((buildBuckets key id xs).val j).length)).sum=xs.length := by
    rw [←List.ofFn_eq_map,List.sum_ofFn]
    simp only [buildBuckets_val]
    exact bucket_sum_length key id xs
  rw [hs]
  omega

private theorem flatMap_key_filter_perm {α : Type} {k : ℕ} (key : α → Fin k)
    (keys : List (Fin k)) (hn : keys.Nodup) (xs : List α) :
    (keys.flatMap fun j =>xs.filter (fun x =>decide (key x=j))).Perm
      (xs.filter (fun x =>decide (key x∈keys))) := by
  induction keys with
  | nil =>simp
  | cons j rest ih =>
    obtain ⟨hj,hr⟩:=List.nodup_cons.mp hn
    rw [List.flatMap_cons]
    have hp : (xs.filter (fun x =>decide (key x=j))++xs.filter (fun x =>decide (key x∈rest))).Perm
        (xs.filter (fun x =>decide (key x∈j::rest))) := by
      clear ih
      induction xs with
      | nil =>simp
      | cons x tail iht =>
        rw [List.filter_cons,List.filter_cons,List.filter_cons]
        by_cases hx : key x=j
        · simp only [hx,hj,List.mem_cons_self,decide_true,decide_false,Bool.false_eq_true,
            ↓reduceIte,List.cons_append]
          exact List.Perm.cons x iht
        · by_cases hm : key x∈rest
          · have hall : key x∈j::rest :=List.mem_cons_of_mem _ hm
            simp only [hx,hm,hall,decide_true,decide_false,Bool.false_eq_true,↓reduceIte]
            exact List.perm_middle.trans (List.Perm.cons x iht)
          · have hall : key x∉j::rest :=by simp [hx,hm]
            simp only [hx,hm,hall,decide_false,Bool.false_eq_true,↓reduceIte]
            exact iht
    exact (List.Perm.append_left _ (ih hr)).trans hp

theorem storedBucketOrder_perm {α : Type} {k : ℕ} (key : α → Fin k) (xs : List α) :
    (storedBucketOrder key xs).val.Perm xs := by
  rw [storedBucketOrder_val]
  have h:=flatMap_key_filter_perm key (List.finRange k) (List.nodup_finRange k) xs
  simpa only [List.mem_finRange,decide_true,List.filter_true] using h

theorem storedBucketOrder_sorted {α : Type} {k : ℕ} (key : α → Fin k) (xs : List α) :
    (storedBucketOrder key xs).val.Pairwise (fun x y =>key x≤key y) := by
  rw [storedBucketOrder_val]
  have hgen : ∀keys : List (Fin k),keys.Pairwise (·≤·) →
      (keys.flatMap fun j =>xs.filter (fun x =>decide (key x=j))).Pairwise (fun x y =>key x≤key y) := by
    intro keys hp
    induction keys with
    | nil =>simp
    | cons j rest ih =>
      obtain ⟨hj,hr⟩:=List.pairwise_cons.mp hp
      rw [List.flatMap_cons,List.pairwise_append]
      refine ⟨?_,ih hr,?_⟩
      · apply List.Pairwise.imp_of_mem (R:=fun _ _ =>True) _ (by simp [List.pairwise_iff_getElem])
        intro a b ha hb h
        rw [of_decide_eq_true (List.mem_filter.mp ha).2,of_decide_eq_true (List.mem_filter.mp hb).2]
      · intro a ha b hb
        obtain ⟨j',hj',hb'⟩:=List.mem_flatMap.mp hb
        rw [of_decide_eq_true (List.mem_filter.mp ha).2,of_decide_eq_true (List.mem_filter.mp hb').2]
        exact hj j' hj'
  apply hgen
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact Fin.mk_le_mk.mpr (Nat.le_of_lt hij)

end SSSP.Primitives
