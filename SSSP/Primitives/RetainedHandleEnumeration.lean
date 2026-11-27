import SSSP.Primitives.RetainedScalarGeneration

/-! Materialize bounded scalar record handles in one retained column. The
finite range list is a proof-only view; the producer executes the indexed
write loop, including the empty case. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def enumerateRetainedHandles {capacity : ℕ} (length : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+length≤capacity) : Comp (RetainedScalarAllocation (Fin length) length before live) :=
  generateRetainedScalarArray (.index length) before live bounded disjoint length space
    (fun i=>Comp.emit .wordAdd (⟨i.val+0,by simpa only [Nat.add_zero] using i.isLt⟩ : Fin length))

@[simp] theorem enumerateRetainedHandles_at {capacity : ℕ} (length : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+length≤capacity) (i : Fin length) :
    (enumerateRetainedHandles length before live bounded disjoint space).val.table.cells[i.val]'(by
      rw [(enumerateRetainedHandles length before live bounded disjoint space).val.table.size_eq];exact i.isLt)=i :=by
  unfold enumerateRetainedHandles
  rw [generateRetainedScalarArray_at]
  apply Fin.ext
  exact Nat.add_zero _

theorem enumerateRetainedHandles_contents {capacity : ℕ} (length : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+length≤capacity) :
    (enumerateRetainedHandles length before live bounded disjoint space).val.table.cells.toList=List.finRange length :=by
  apply List.ext_getElem
  · simp only [Array.length_toList,(enumerateRetainedHandles length before live bounded disjoint space).val.table.size_eq,List.length_finRange]
  · intro i hi hj
    have hn : i<length :=by simpa only [List.length_finRange] using hj
    apply Fin.ext
    simpa only [Array.getElem_toList,List.getElem_finRange,Fin.val_cast] using
      congrArg Fin.val (enumerateRetainedHandles_at length before live bounded disjoint space ⟨i,hn⟩)

theorem enumerateRetainedHandles_cost {capacity : ℕ} (length : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+length≤capacity) :
    (enumerateRetainedHandles length before live bounded disjoint space).cost≤10*length+15 :=
  generateRetainedScalarArray_cost (.index length) before live bounded disjoint length space _ 1 (by intro i;exact le_rfl)

end SSSP.Primitives
