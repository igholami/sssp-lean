import SSSP.Model.CostModel
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Decode a bounded numeric sum address by comparison/branch and, for the
right segment, subtraction of the actual stored segment length. -/
noncomputable def splitStoredFinSum {left right : ℕ} (i : Fin (left+right)) :
    Comp {part : Fin left⊕Fin right //finSumFinEquiv part=i} := by
  let test:=Comp.emit .wordCmp (decide (i.val<left))
  let branch:=Comp.emit .branch test.val
  let run : Comp {part : Fin left⊕Fin right //finSumFinEquiv part=i}:=
    if hi:branch.val=true then
      have hb:i.val<left:=of_decide_eq_true hi
      Comp.pure ⟨Sum.inl ⟨i.val,hb⟩,Fin.ext rfl⟩
    else
      have hb : left ≤ i.val:=Nat.le_of_not_gt (fun h=>hi (decide_eq_true h))
      let offset:=Comp.emit .wordSub (i.val-left)
      have hbound:offset.val<right:=by have h:=i.isLt;change i.val-left<right;omega
      have he:finSumFinEquiv (Sum.inr (⟨offset.val,hbound⟩ : Fin right))=i := by
        apply Fin.ext
        change left+(i.val-left)=i.val
        omega
      {val:=⟨Sum.inr ⟨offset.val,hbound⟩,he⟩,trace:=offset.trace}
  exact {val:=run.val,trace:=test.trace++branch.trace++run.trace}

theorem splitStoredFinSum_cost {left right : ℕ} (i : Fin (left+right)) :
    (splitStoredFinSum i).cost≤3 := by
  unfold splitStoredFinSum
  simp only [Comp.cost,List.length_append]
  split_ifs <;> change 1+1+_≤3
  · change 1+1+0≤3
    omega
  · change 1+1+1≤3
    omega
end SSSP.Primitives
