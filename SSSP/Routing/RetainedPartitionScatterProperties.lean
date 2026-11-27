import SSSP.Routing.RetainedPartitionScatter

/-! Erased interval membership characterizes writes to the actual retained
part-ID column. It is never used to find a handle at runtime. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

def partitionIntervalContains {capacity v : ℕ}
    (order : RetainedScalarArray capacity (Fin v) v) (cursor fuel : ℕ) (x : Fin v) : Prop :=
  ∃ i : Fin v, cursor ≤ i.val ∧ i.val < cursor + fuel ∧
    order.cells[i.val]'(by rw [order.size_eq];exact i.isLt)=x

theorem scatterPartitionInterval_value {capacity v : ℕ} {live : List (ScalarSpan capacity)}
    (order : RetainedScalarArray capacity (Fin v) v) (orderOwned : ScalarArrayOwnership live order)
    (rep : Fin v) (fuel cursor : ℕ) (budget : cursor+fuel≤v)
    (out : PartitionScatterColumn (v:=v) live) (apart : order.span.Disjoint out.table.span) (x : Fin v) :
    let result:=(scatterPartitionInterval order orderOwned rep fuel cursor budget out apart).val.val
    result.table.cells[x.val]'(by rw [result.table.size_eq];exact x.isLt)=
      if partitionIntervalContains order cursor fuel x then rep else
        out.table.cells[x.val]'(by rw [out.table.size_eq];exact x.isLt) :=by
  classical
  induction fuel generalizing cursor out with
  | zero=>
    rw [scatterPartitionInterval]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
    have absent : ¬partitionIntervalContains order cursor 0 x :=by rintro ⟨i,lo,hi,same⟩;omega
    simp only [absent,↓reduceIte]
  | succ fuel ih=>
    rw [scatterPartitionInterval]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    let first : Fin v:=⟨cursor,by omega⟩
    let handle:=readRetainedScalar order orderOwned first
    let written:=writeRetainedScalar out.table out.owned handle.val rep
    let next : PartitionScatterColumn (v:=v) live:={table:=written.val,owned:=writeRetainedScalar_owned _ _ _ _}
    have tail:=ih (cursor+1) (by omega) next
      (by change order.span.Disjoint written.val.span;rw [writeRetainedScalar_span];exact apart)
    change _=if partitionIntervalContains order cursor (fuel+1) x then rep else _
    rw [tail]
    have split : partitionIntervalContains order cursor (fuel+1) x ↔
        handle.val=x ∨partitionIntervalContains order (cursor+1) fuel x :=by
      constructor
      · rintro ⟨i,lo,hi,same⟩
        by_cases atFirst : i.val=cursor
        · left
          rw [readRetainedScalar_val]
          have identical : i=first :=Fin.ext atFirst
          simpa only [identical] using same
        · right
          exact ⟨i,by omega,by omega,same⟩
      · rintro (same|⟨i,lo,hi,same⟩)
        · exact ⟨first,le_rfl,by change cursor<cursor+(fuel+1);omega,(readRetainedScalar_val _ _ _).symm.trans same⟩
        · exact ⟨i,by omega,by omega,same⟩
    rw [split]
    by_cases later : partitionIntervalContains order (cursor+1) fuel x
    · simp only [later,or_true,↓reduceIte]
    · simp only [later,or_false,↓reduceIte]
      change (writeRetainedScalar out.table out.owned handle.val rep).val.cells[x.val]'_=_
      simp only [writeRetainedScalar_cells,Array.getElem_set]
      by_cases same : handle.val=x
      · have indexEq : handle.val.val=x.val :=congrArg Fin.val same
        simp only [same,indexEq,↓reduceIte]
      · have indexNe : handle.val.val≠x.val :=fun eq=>same (Fin.ext eq)
        simp only [same,indexNe,Ne.symm indexNe,↓reduceIte]

end SSSP.Routing
