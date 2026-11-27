import SSSP.Local.GroupedAlignment

/-! Sum the actual median-pruning work over bounded-ID name groups. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem buildGroupedAlignment_cost {b k : ℕ} (N : ℕ) (keys : Fin k →ℝ)
    (groups : Fin k →List (MedianRecord b)) (total : ℕ)
    (hmax : ∀name,(groups name).length≤total)
    (hsize : ((List.finRange k).map (fun name =>(groups name).length)).sum≤total) :
    (buildGroupedAlignment N keys groups).cost≤1110*total+
      ((Nat.log 2 total+1)*(100*(Nat.log 2 N+1)+73)+10)*k := by
  let charge:=100*(Nat.log 2 N+1)+73
  let overhead:=(Nat.log 2 total+1)*charge+8
  have hpoint : ∀name,(readAlignmentGroup N keys groups name).cost≤1110*(groups name).length+overhead :=by
    intro name
    have h:=readAlignmentGroup_cost N keys groups name
    have hl : Nat.log 2 (groups name).length≤Nat.log 2 total :=Nat.log_mono_right (hmax name)
    have hm:=Nat.mul_le_mul_right charge (Nat.add_le_add_right hl 1)
    change (readAlignmentGroup N keys groups name).cost≤1110*(groups name).length+
      (Nat.log 2 (groups name).length+1)*charge+8 at h
    omega
  have hformula : ∀names : List (Fin k),
      (names.map (fun name =>1110*(groups name).length+overhead)).sum=
        1110*(names.map (fun name =>(groups name).length)).sum+overhead*names.length :=by
    intro names
    induction names with
    | nil =>simp
    | cons name rest ih =>simp only [List.map_cons,List.sum_cons,List.length_cons,ih];ring
  have hs : ((List.finRange k).map (fun name =>(readAlignmentGroup N keys groups name).cost)).sum≤
      ((List.finRange k).map (fun name =>1110*(groups name).length+overhead)).sum :=
    List.sum_le_sum (fun name hn =>hpoint name)
  rw [hformula,List.length_finRange] at hs
  have hsum : ((List.finRange k).map (fun name =>(readAlignmentGroup N keys groups name).cost)).sum≤
      1110*total+overhead*k :=by omega
  unfold buildGroupedAlignment
  rw [buildDependentTable_cost]
  calc 2*k+_ ≤2*k+(1110*total+overhead*k) :=Nat.add_le_add_left hsum _
       _ =1110*total+((Nat.log 2 total+1)*(100*(Nat.log 2 N+1)+73)+10)*k :=by
         dsimp [overhead,charge]
         ring

end SSSP.Local
