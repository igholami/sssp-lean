import SSSP.Primitives.RetainedHandleGroupKeys
import SSSP.Primitives.RetainedPairKeyOrder
import SSSP.Primitives.RetainedGroupRangeSemantics

/-! Correctness of the returned, retained group intervals. These theorems use
only the actual key and boundary columns; no list of groups is constructed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

variable {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p → Comp (Fin firstCount)) (readSecond : Fin p → Comp (Fin secondCount))
    (space : before.cursor+8*length+firstCount+secondCount+64≤capacity)

theorem buildRetainedHandleGroups_contents :
    let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    out.keys.sorted.output.cells.toList=
      (pairCountingSort (fun h=>(readFirst h).val) (fun h=>(readSecond h).val) input.cells.toList).val :=by
  unfold buildRetainedHandleGroups allocateRetainedGroupBuffers retainPairKeyColumns
  simp only [Comp.invoke_val,retainedPairSort_contents]

theorem buildRetainedHandleGroups_key_at (position : Fin length) :
    let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    retainedPairKey out.keys.first.table out.keys.second.table position.val=
      (some (readFirst (readRetainedScalar out.keys.sorted.output out.keys.sorted.owned position).val).val,
       some (readSecond (readRetainedScalar out.keys.sorted.output out.keys.sorted.owned position).val).val) :=by
  let core:=(retainPairKeyColumns length firstCount secondCount before live bounded disjoint input input_owned
    readFirst readSecond (by omega)).val
  change retainedPairKey core.first.table core.second.table position.val=
    (some (readFirst (readRetainedScalar core.sorted.output core.sorted.owned position).val).val,
     some (readSecond (readRetainedScalar core.sorted.output core.sorted.owned position).val).val)
  rw [retainedPairKey_read core.first.table core.first_owned core.second.table core.second.owned position]
  simp only [readRetainedScalar_val]
  rw [retainPairKeyColumns_first,retainPairKeyColumns_second]
  simp only [readRetainedScalar_val]
  rfl

theorem buildRetainedHandleGroups_between_equal :
    let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    let key:=retainedPairKey out.keys.first.table out.keys.second.table
    ∀a b c,a≤b → b≤c → c<length → key a=key c → key a=key b :=by
  have h:=retainPairKeyColumns_between_equal length firstCount secondCount before live bounded disjoint
    input input_owned readFirst readSecond (by omega)
  simpa only [buildRetainedHandleGroups,allocateRetainedGroupBuffers,Comp.invoke_val] using h

theorem buildRetainedHandleGroups_homogeneous :
    let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    let key:=retainedPairKey out.keys.first.table out.keys.second.table
    ∀g : Fin length,g.val<out.count.val → ∀x y,out.columns.lo g≤x → x<out.columns.hi g →
      out.columns.lo g≤y → y<out.columns.hi g → key x=key y :=by
  let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
  let key:=retainedPairKey out.keys.first.table out.keys.second.table
  have partition:=buildRetainedHandleGroups_partition length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space
  have boundaries:=buildRetainedHandleGroups_key_boundaries length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space
  change ∀g : Fin length,g.val<out.count.val → ∀x y,out.columns.lo g≤x → x<out.columns.hi g →
    out.columns.lo g≤y → y<out.columns.hi g → key x=key y
  intro g used x y xl xr yl yr
  exact (partition.homogeneous key boundaries g used x xl xr).trans
    (partition.homogeneous key boundaries g used y yl yr).symm

theorem buildRetainedHandleGroups_same_group :
    let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    let key:=retainedPairKey out.keys.first.table out.keys.second.table
    ∀x y,x<length → y<length → key x=key y → ∀i j : Fin length,
      i.val<out.count.val → j.val<out.count.val →
      out.columns.lo i≤x → x<out.columns.hi i →
      out.columns.lo j≤y → y<out.columns.hi j → i=j :=by
  let out:=(buildRetainedHandleGroups length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
  let key:=retainedPairKey out.keys.first.table out.keys.second.table
  have partition:=buildRetainedHandleGroups_partition length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space
  have boundaries:=buildRetainedHandleGroups_key_boundaries length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space
  have between:=buildRetainedHandleGroups_between_equal length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space
  change ∀x y,x<length → y<length → key x=key y → ∀i j : Fin length,
    i.val<out.count.val → j.val<out.count.val → out.columns.lo i≤x → x<out.columns.hi i →
    out.columns.lo j≤y → y<out.columns.hi j → i=j
  intro x y xn yn equal i j iu ju il ir jl jr
  by_cases ordered : x≤y
  · exact partition.same_group_of_equal key boundaries between x y ordered yn equal i j iu ju il ir jl jr
  · exact (partition.same_group_of_equal key boundaries between y x (by omega) xn equal.symm j i ju iu jl jr il ir).symm

end SSSP.Primitives
