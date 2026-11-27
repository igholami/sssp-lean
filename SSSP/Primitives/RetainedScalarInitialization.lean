import SSSP.Primitives.RetainedScalarArray
import SSSP.Primitives.SFMScalarTables

/-! Allocate and initialize a scalar column in its actual ambient-arena span.
The temporary replicated array denotes unread cells; the fill loop writes every
cell using the returned physical payload base before the table is exposed. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

private def initializeRetainedBlock {capacity : ℕ} {α : Type} (kind : ScalarCell α)
    (fill : α) (n : ℕ) (span : ScalarSpan capacity) (_length : span.length=n) :
    Comp (InitializedScalarArray α n) :=by
  let unread:=Array.replicate n fill
  let run:=initializeReservedScalarTable kind fill n span.payload unread (by change (Array.replicate n fill).size=n;exact Array.size_replicate)
  have hs : run.val.size=n :=initializeReservedScalarTable_size kind fill n span.payload unread _
  have hf : InitializedScalarPrefix run.val.toList run.val n :=by
    refine ⟨by simp only [Array.length_toList],by simpa only [Array.length_toList,hs] using (le_rfl : n≤n),?_⟩
    intro i hi
    simp only [Array.getElem_toList]
  exact {val:=⟨run.val,hs,hf⟩,trace:=run.trace}

private theorem initializeRetainedBlock_cost {capacity : ℕ} {α : Type} (kind : ScalarCell α)
    (fill : α) (n : ℕ) (span : ScalarSpan capacity) (length : span.length=n) :
    (initializeRetainedBlock kind fill n span length).cost=8*n+4 :=
  initializeReservedScalarTable_cost kind fill n span.payload (Array.replicate n fill) _

def initializeRetainedScalarArray {capacity : ℕ} {α : Type} (kind : ScalarCell α) (fill : α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+3+n≤capacity) : Comp (RetainedScalarAllocation α n before live) :=
  allocateRetainedScalarArray kind before live bounded disjoint n space (initializeRetainedBlock kind fill n)

theorem initializeRetainedScalarArray_cost {capacity : ℕ} {α : Type} (kind : ScalarCell α) (fill : α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+3+n≤capacity) :
    (initializeRetainedScalarArray kind fill before live bounded disjoint n space).cost=8*n+15 :=by
  rw [initializeRetainedScalarArray,allocateRetainedScalarArray_cost,initializeRetainedBlock_cost]
  omega

theorem initializeRetainedScalarArray_at {capacity : ℕ} {α : Type} (kind : ScalarCell α) (fill : α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+3+n≤capacity) (i : Fin n) :
    (initializeRetainedScalarArray kind fill before live bounded disjoint n space).val.table.cells[i.val]'(by
      rw [(initializeRetainedScalarArray kind fill before live bounded disjoint n space).val.table.size_eq];exact i.isLt)=fill :=by
  unfold initializeRetainedScalarArray allocateRetainedScalarArray initializeRetainedBlock
  exact initializeReservedScalarTable_at kind fill n (allocateScalarSpan before n space).val.span.payload
    (Array.replicate n fill) _ i.val i.isLt

end SSSP.Primitives
