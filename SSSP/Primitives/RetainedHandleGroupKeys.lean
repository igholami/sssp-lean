import SSSP.Primitives.RetainedHandleGroupPartition
import SSSP.Primitives.RetainedGroupKeyScan
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

theorem scanRetainedGroupBuffers_key_boundaries {capacity p k l : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (length : ℕ) (out : RetainedGroupBuffers p length k l before live) :
    CompletedGroupKeyBoundaries (scanRetainedGroupBuffers length out).val.columns
      (scanRetainedGroupBuffers length out).val.count.val
      (retainedPairKey out.keys.first.table out.keys.second.table) :=by
  by_cases hz : length=0
  · subst length
    unfold scanRetainedGroupBuffers
    simp only [Comp.emit_val,decide_true,↓reduceDIte,Comp.pure_val]
    intro position positive before
    omega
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
    have keys : GroupKeyBoundaries columns (zero.val+1) row
        (retainedPairKey out.keys.first.table out.keys.second.table) :=by
      intro position positive before
      change position<0+0+1 at before
      omega
    have previous : retainedPairKey out.keys.first.table out.keys.second.table ((zero.val+1)-1)=
        (some first.val,some second.val) :=by
      simpa only [Nat.add_sub_cancel] using
        retainedPairKey_read out.keys.first.table out.first_owned out.keys.second.table out.second_owned row
    have hp:=scanGroupBoundaries_key_boundaries length out.keys.first.table out.first_owned out.keys.second.table out.second_owned
      (zero.val+1) row (by change 0<0+1;omega) first.val second.val columns fs out.firstEnds ss out.secondEnds opened keys previous
    unfold scanRetainedGroupBuffers
    simp only [Comp.emit_val,hz,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val]
    exact hp

theorem buildRetainedHandleGroups_key_boundaries {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p→Comp (Fin firstCount)) (readSecond : Fin p→Comp (Fin secondCount))
    (space : before.cursor+8*length+firstCount+secondCount+64≤capacity) :
    let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    CompletedGroupKeyBoundaries out.columns out.count.val (retainedPairKey out.keys.first.table out.keys.second.table) :=by
  have hp:=scanRetainedGroupBuffers_key_boundaries length
    (allocateRetainedGroupBuffers length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
  unfold buildRetainedHandleGroups
  simp only [Comp.invoke_val,RetainedHandleGroups.columns]
  unfold CompletedGroupKeyBoundaries GroupBoundaryColumns.lo at hp ⊢
  exact hp

end SSSP.Primitives
