import SSSP.Primitives.RetainedHandleGroups
import SSSP.Primitives.RetainedGroupBoundaryPartition

/-! The actual grouped-output constructor produces a contiguous partition of
all sorted rows, including its charged empty-input branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

theorem scanRetainedGroupBuffers_partition {capacity p k l : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (length : ℕ) (out : RetainedGroupBuffers p length k l before live) :
    GroupRangePartition (scanRetainedGroupBuffers length out).val.columns
      (scanRetainedGroupBuffers length out).val.count.val :=by
  by_cases hz : length=0
  · subst length
    unfold scanRetainedGroupBuffers
    simp only [Comp.emit_val,decide_true,↓reduceDIte,Comp.pure_val]
    refine ⟨le_rfl,fun _=>rfl,?_,?_,?_,?_⟩
    · intro g;exact Fin.elim0 g
    · intro positive;omega
    · intro g;exact Fin.elim0 g
    · intro g;exact Fin.elim0 g
  · have hn : 0<length :=by omega
    let zero:=Comp.emit .wordAdd (0+0)
    let row : Fin length:=⟨zero.val,by change 0<length;exact hn⟩
    let first:=readRetainedScalar out.keys.first.table out.first_owned row
    let second:=readRetainedScalar out.keys.second.table out.second_owned row
    let written:=writeRetainedScalar out.starts.table out.columns.starts_owned row zero.val
    let columns : GroupBoundaryColumns capacity length out.inventory := {
      starts:=written.val
      ends:=out.ends.table
      starts_owned:=writeRetainedScalar_owned _ _ _ _
      ends_owned:=out.ends.owned
      separate:=by rw [writeRetainedScalar_span];exact out.columns.separate }
    have opened : OpenGroupPartition columns (zero.val+1) row :=by
      refine ⟨by change 0+1≤length;omega,?_,?_,?_⟩
      · simp only [GroupBoundaryColumns.lo,columns,written,writeRetainedScalar_cells,row,zero,Comp.emit_val,
          Nat.zero_add,Array.getElem_set,↓reduceIte]
      · intro i used
        have hi : i.val=0 :=by change i.val≤0 at used;omega
        simp only [GroupBoundaryColumns.lo,columns,written,writeRetainedScalar_cells,row,zero,Comp.emit_val,
          Nat.zero_add,Array.getElem_set,hi,↓reduceIte]
        omega
      · intro i earlier
        change i.val<0 at earlier
        omega
    have fs : out.keys.first.table.span.Disjoint columns.starts.span :=by rw [writeRetainedScalar_span];exact out.firstStarts
    have ss : out.keys.second.table.span.Disjoint columns.starts.span :=by rw [writeRetainedScalar_span];exact out.secondStarts
    have hp:=scanGroupBoundaries_partition length out.keys.first.table out.first_owned out.keys.second.table out.second_owned
      (zero.val+1) row (by change 0<0+1;omega) first.val second.val columns fs out.firstEnds ss out.secondEnds opened
    unfold scanRetainedGroupBuffers
    simp only [Comp.emit_val,hz,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val]
    exact hp

theorem buildRetainedHandleGroups_partition {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+8*length+firstCount+secondCount+64≤capacity) :
    let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    GroupRangePartition out.columns out.count.val :=by
  have hp:=scanRetainedGroupBuffers_partition length
    (allocateRetainedGroupBuffers length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
  unfold buildRetainedHandleGroups
  simp only [Comp.invoke_val,RetainedHandleGroups.columns]
  refine ⟨hp.count_le,hp.empty,?_,?_,?_,?_⟩
  · intro g used;exact hp.valid g used
  · intro positive;exact hp.first positive
  · intro g next;exact hp.adjacent g next
  · intro g last;exact hp.last g last

end SSSP.Primitives
