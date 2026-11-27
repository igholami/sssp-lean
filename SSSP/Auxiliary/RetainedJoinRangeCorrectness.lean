import SSSP.Auxiliary.StoredJoinRangeSemantics

/-! Semantic correctness of one indexed join range. Compatibility and row
coverage are properties of the produced key groups, not cost hypotheses. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary.StoredJoinRanges
open SSSP.Model SSSP.Primitives

variable {capacity n requests rows : ℕ} {live : List (ScalarSpan capacity)}

def PointerValid (compatiblePair : Fin requests→Fin rows→Prop)
    (pointers : RetainedScalarArray capacity ℕ requests) (request : Fin requests) : Prop :=
  pointerView pointers request=0 ∨∃row : Fin rows,pointerView pointers request=row.val+1 ∧compatiblePair request row

def RangeCompatible (compatiblePair : Fin requests→Fin rows→Prop)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n) (lo hi : ℕ) : Prop :=
  ∀request,rangeContainsRequest order lo hi request→∀j : Fin n,lo≤j.val→j.val<hi→
    ∀row : (handleView order j).val<rows,compatiblePair request ⟨(handleView order j).val,row⟩

def RangeRowCoverage (order : RetainedScalarArray capacity (Fin (requests+rows)) n) (lo hi : ℕ) : Prop :=
  ∀request,rangeContainsRequest order lo hi request→
    ∃j : Fin n,lo≤j.val ∧j.val<hi ∧(handleView order j).val<rows

theorem scanJoinRows_valid (compatiblePair : Fin requests→Fin rows→Prop)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (owned : ScalarArrayOwnership live order) (lo hi : ℕ) (hhi : hi≤n)
    (compatible : RangeCompatible compatiblePair order lo hi) (request : Fin requests)
    (contains : rangeContainsRequest order lo hi request) :
    (scanJoinRows order owned hi hhi lo (⟨0+0,by omega⟩ : Fin (rows+1))).val.val=0 ∨
      ∃row : Fin rows,(scanJoinRows order owned hi hhi lo (⟨0+0,by omega⟩ : Fin (rows+1))).val.val=row.val+1 ∧compatiblePair request row :=by
  rcases scanJoinRows_sound order owned hi hhi lo (⟨0+0,by omega⟩ : Fin (rows+1)) with same|⟨j,hlo,hhi',hr,hcode⟩
  · left
    exact congrArg Fin.val same
  · right
    exact ⟨⟨(handleView order j).val,hr⟩,hcode,compatible request contains j hlo hhi' hr⟩

theorem scatterSelectedRange_valid (compatiblePair : Fin requests→Fin rows→Prop)
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (owned : ScalarArrayOwnership live order) (lo hi : ℕ) (hhi : hi≤n)
    (compatible : RangeCompatible compatiblePair order lo hi)
    (pointers : RetainedScalarArray capacity ℕ requests) (permission : ScalarArrayOwnership live pointers)
    (separate : order.span.Disjoint pointers.span) (request : Fin requests)
    (prior : PointerValid compatiblePair pointers request) :
    PointerValid compatiblePair
      (scatterJoinRequests order owned hi hhi lo
        (scanJoinRows order owned hi hhi lo (⟨0+0,by omega⟩ : Fin (rows+1))).val pointers permission separate).val request :=by
  unfold PointerValid
  rw [scatterJoinRequests_pointer]
  by_cases contains : rangeContainsRequest order lo hi request
  · simp only [contains,↓reduceIte]
    exact scanJoinRows_valid compatiblePair order owned lo hi hhi compatible request contains
  · simp only [contains,↓reduceIte]
    exact prior

theorem scatterSelectedRange_present
    (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (owned : ScalarArrayOwnership live order) (lo hi : ℕ) (hhi : hi≤n)
    (coverage : RangeRowCoverage order lo hi)
    (pointers : RetainedScalarArray capacity ℕ requests) (permission : ScalarArrayOwnership live pointers)
    (separate : order.span.Disjoint pointers.span) (request : Fin requests)
    (prior : 0<pointerView pointers request ∨rangeContainsRequest order lo hi request) :
    0<pointerView (scatterJoinRequests order owned hi hhi lo
      (scanJoinRows order owned hi hhi lo (⟨0+0,by omega⟩ : Fin (rows+1))).val pointers permission separate).val request :=by
  rw [scatterJoinRequests_pointer]
  by_cases contains : rangeContainsRequest order lo hi request
  · simp only [contains,↓reduceIte]
    exact scanJoinRows_present order owned hi hhi lo _ (coverage request contains)
  · simp only [contains,↓reduceIte]
    exact prior.resolve_right contains

end SSSP.Auxiliary.StoredJoinRanges
