import SSSP.Local.OwnerDecomposition

/-! Erased arithmetic for the physical endpoint-increment degree scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open scoped Classical

private theorem endpoint_indicator_sum {n : ℕ} (parent : Fin n→Option (Fin n)) (active : Fin n→Prop)
    (xs : List (Fin n)) (u : Fin n) :
    (xs.map fun v=>if active v then (if v=u then (1:ℕ) else 0)+(if parent v=some u then 1 else 0) else 0).sum=
      (xs.filter fun v=>decide (active v ∧v=u)).length+
      (xs.filter fun v=>decide (active v ∧parent v=some u)).length :=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
      simp only [List.map_cons,List.sum_cons,List.filter_cons]
      simp only [Bool.decide_and] at ih ⊢
      by_cases same : a=u
      · subst a
        by_cases ha : active u <;> by_cases hp : parent u=some u
        all_goals simp only [ha,hp,decide_true,decide_false,Bool.true_and,Bool.false_and,
          Bool.and_true,Bool.and_false,Bool.false_eq_true,↓reduceIte,List.length_cons,ih] <;> omega
      · by_cases ha : active a <;> by_cases hp : parent a=some u
        all_goals simp only [ha,same,hp,decide_true,decide_false,Bool.true_and,Bool.false_and,
          Bool.and_true,Bool.and_false,Bool.false_eq_true,↓reduceIte,List.length_cons,ih] <;> omega

 theorem parentDegree_sum {n : ℕ} (F : RootedTree n) (active : Fin n→Prop) (u : Fin n) :
    ((List.finRange n).map fun v=>if active v then
      (if v=u then (1:ℕ) else 0)+(if F.parent v=some u then 1 else 0) else 0).sum=
      (if active u then 1 else 0)+((F.children u).filter fun v=>decide (active v)).length :=by
  rw [endpoint_indicator_sum]
  have singleton : ((List.finRange n).filter fun v=>decide (active v ∧v=u)).toFinset=
      if active u then {u} else ∅ :=by
    ext v
    by_cases enabled : active u <;> by_cases same : v=u <;> simp [enabled,same]
  have first : ((List.finRange n).filter fun v=>decide (active v ∧v=u)).length=
      if active u then 1 else 0 :=by
    rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),singleton]
    split <;> simp
  rw [first]
  congr 1
  have filters : (List.finRange n).filter (fun v=>decide (active v ∧F.parent v=some u))=
      (F.children u).filter fun v=>decide (active v) :=by
    simp only [RootedTree.children,List.filter_filter]
    congr 1
    funext v
    by_cases enabled : active v <;> by_cases hp : F.parent v=some u <;> simp [enabled,hp]
  rw [filters]

end SSSP.Local
