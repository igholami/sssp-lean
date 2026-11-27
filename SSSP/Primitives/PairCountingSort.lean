import SSSP.Primitives.SearchSelect
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

variable {α : Type} {k l : ℕ}
 (first : α → Fin k) (second : α → Fin l)

def pairCountingSort (xs : List α) : Comp (List α) :=
 Comp.bind (countingSort l second xs) (countingSort k first)

theorem pairCountingSort_perm (xs : List α) : (pairCountingSort first second xs).val.Perm xs := by
 exact (countingSort_perm k first _).trans (countingSort_perm l second xs)

theorem filter_commute (p q : α → Bool) (xs : List α) :
 (xs.filter p).filter q=(xs.filter q).filter p := by
 rw [List.filter_filter,List.filter_filter]
 apply List.filter_congr
 intro x hx
 exact Bool.and_comm _ _

theorem pairCountingSort_stable (xs : List α) (a : Fin k) (b : Fin l) :
 (((pairCountingSort first second xs).val.filter (fun x=>decide (first x=a))).filter
   (fun x=>decide (second x=b))) =
 (xs.filter (fun x=>decide (first x=a))).filter (fun x=>decide (second x=b)) := by
 change (((countingSort k first (countingSort l second xs).val).val.filter
   (fun x=>decide (first x=a))).filter (fun x=>decide (second x=b)))=_
 rw [countingSort_stable,filter_commute,countingSort_stable,filter_commute]

theorem pairCountingSort_cost (xs : List α) :
 (pairCountingSort first second xs).cost ≤ 14*xs.length+7*(k+l) := by
 have hs := countingSort_cost_le l second xs
 have hf := countingSort_cost_le k first (countingSort l second xs).val
 have hl := (countingSort_perm l second xs).length_eq
 unfold pairCountingSort
 rw [Comp.bind_cost']
 rw [hl] at hf
 omega

theorem pairCountingSort_sorted (xs : List α) :
 (pairCountingSort first second xs).val.Pairwise (fun x y=>first x≤first y ∧
   (first x=first y → second x≤second y)) := by
 have hr : (pairCountingSort first second xs).val.Pairwise (fun x y=>first x≤first y) :=
   countingSort_sorted k first _
 have hf : ∀j : Fin k,((pairCountingSort first second xs).val.filter
   (fun x=>decide (first x=j))).Pairwise (fun x y=>second x≤second y) := by
   intro j
   change ((countingSort k first (countingSort l second xs).val).val.filter
     (fun x=>decide (first x=j))).Pairwise _
   rw [countingSort_stable]
   exact (countingSort_sorted l second xs).filter _
 apply List.pairwise_iff_forall_sublist.mpr
 intro x y hxy
 refine ⟨List.pairwise_iff_forall_sublist.mp hr hxy,?_⟩
 intro he
 have hq := List.pairwise_filter.mp (hf (first x))
 have hp := List.pairwise_iff_forall_sublist.mp hq hxy
 exact hp (by simp) (by simp [he])

end SSSP.Primitives
