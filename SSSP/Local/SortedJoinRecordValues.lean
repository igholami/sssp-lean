import SSSP.Local.LocalJoinKruskal

/-! Value identities for already ordered input. These are used only to certify
an implemented ordering backend; they do not erase the cost of executing a
comparison sort. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model
open scoped Classical

 theorem mergeComp_eq_append_of_cross_order {α : Type} (key : α→ℝ)
    (left right : List α) (hcross : ∀a∈left,∀b∈right,key a≤key b) :
    (mergeComp key left right).val=left++right :=by
  induction left with
  | nil =>simp [mergeComp]
  | cons a rest ih =>
    cases right with
    | nil =>simp [mergeComp]
    | cons b tail =>
      have hab:=hcross a List.mem_cons_self b List.mem_cons_self
      have ht:=ih (fun x hx y hy=>hcross x (List.mem_cons_of_mem _ hx) y hy)
      simp only [mergeComp,Comp.bind_val',Comp.realLe,hab,decide_true,ite_true,Comp.emit_val,ht,List.cons_append]

 theorem mergeSortAux_eq_self_of_sorted {α : Type} (key : α→ℝ) (fuel : ℕ) (values : List α)
    (hs : values.Pairwise (fun a b=>key a≤key b)) :
    (mergeSortAux key fuel values).val=values :=by
  induction fuel generalizing values with
  | zero =>rfl
  | succ fuel ih =>
    unfold mergeSortAux
    split_ifs with hsmall
    · rfl
    · let mid:=values.length/2
      have hwhole : (values.take mid++values.drop mid).Pairwise (fun a b=>key a≤key b) :=by
        rw [List.take_append_drop]
        exact hs
      obtain ⟨hl,hr,hcross⟩:=List.pairwise_append.mp hwhole
      simp only [Comp.bind_val',Comp.emitN_val]
      rw [ih _ hl,ih _ hr,mergeComp_eq_append_of_cross_order key _ _ hcross,List.take_append_drop]

 theorem mergeSortComp_eq_self_of_sorted {α : Type} (key : α→ℝ) (values : List α)
    (hs : values.Pairwise (fun a b=>key a≤key b)) :
    (mergeSortComp key values).val=values :=
  mergeSortAux_eq_self_of_sorted key _ values hs

end SSSP.Routing
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

 theorem sortLocalJoinRecords_eq_self {n : ℕ} (records : List (LocalJoinRecord n))
    (hs : records.Pairwise (fun a b=>a.2.2≤b.2.2)) :
    (sortLocalJoinRecords records).val=records :=
  SSSP.Routing.mergeSortComp_eq_self_of_sorted _ _ hs

end SSSP.Local
