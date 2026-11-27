import SSSP.Primitives.RetainedEulerConstruction
import SSSP.Primitives.RetainedOccurrenceConstruction

/-! Erased coverage and word bounds for the actual retained Euler output.
These laws discharge the concrete position-table constructor's input proofs. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedEulerResult
variable {capacity n : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    {forest : RootedForest n} {children : RetainedChildLists parents childBefore childLive} {root : Fin n}

theorem entry_lt (result : RetainedEulerResult forest children root) (p : Fin result.totalWord) :
    scalarColumnValues result.column p<n :=by
  have inside : p.val<result.column.cells.size :=by rw [result.column.size_eq];exact p.isLt
  have member:=Array.getElem_mem_toList (xs:=result.column.cells) inside
  rw [result.correct] at member
  obtain ⟨vertex,_,valueEq⟩:=List.mem_map.mp member
  change vertex.val=scalarColumnValues result.column p at valueEq
  rw [←valueEq]
  exact vertex.isLt

theorem covers (result : RetainedEulerResult forest children root)
    (allAncestor : ∀v,forest.IsAncestor root v) (v : Fin n) :
    ∃p : Fin result.totalWord,scalarColumnValues result.column p=v.val :=by
  have member : v.val∈result.column.cells.toList :=by
    rw [result.correct]
    exact List.mem_map.mpr ⟨v,(mem_eulerSubtree_iff forest root v).mpr (allAncestor v),rfl⟩
  obtain ⟨index,inside,valueEq⟩:=List.mem_iff_getElem.mp member
  have bounded : index<result.totalWord :=by
    simpa only [Array.length_toList,result.column.size_eq] using inside
  exact ⟨⟨index,bounded⟩,by simpa only [scalarColumnValues,Array.getElem_toList] using valueEq⟩
end SSSP.Primitives.RetainedEulerResult
