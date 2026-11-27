import SSSP.Primitives.RetainedScalarArray

/-! A scalar column projected directly into a disjoint retained arena span.
No intermediate projection list and no second reservation are evaluated. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

private def projectRetainedBlock {capacity : ℕ} {α β : Type} (kind : ScalarCell α)
    (read : β→Comp α) (n : ℕ) (xs : List β) (hxs : xs.length=n)
    (span : ScalarSpan capacity) (length : span.length=n) : Comp (InitializedScalarArray α n) :=by
  let run:=mapScalarsInSpan kind span n length read xs hxs
  have hs : run.val.size=n :=mapScalarsInSpan_size kind span n length read xs hxs
  have hf : InitializedScalarPrefix run.val.toList run.val n :=by
    rw [mapScalarsInSpan_toList]
    exact mapScalarsInSpan_initialized kind span n length read xs hxs
  exact {val:=⟨run.val,hs,hf⟩,trace:=run.trace}

def projectRetainedScalarArray {capacity : ℕ} {α β : Type} (kind : ScalarCell α)
    (read : β→Comp α) (n : ℕ) (xs : List β) (hxs : xs.length=n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+n≤capacity) : Comp (RetainedScalarAllocation α n before live) :=
  allocateRetainedScalarArray kind before live bounded disjoint n space (projectRetainedBlock kind read n xs hxs)

theorem projectRetainedScalarArray_toList {capacity : ℕ} {α β : Type} (kind : ScalarCell α)
    (read : β→Comp α) (n : ℕ) (xs : List β) (hxs : xs.length=n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+n≤capacity) :
    (projectRetainedScalarArray kind read n xs hxs before live bounded disjoint space).val.table.cells.toList=
      xs.map (fun x=>(read x).val) :=by
  unfold projectRetainedScalarArray allocateRetainedScalarArray projectRetainedBlock
  exact mapScalarsInSpan_toList kind (allocateScalarSpan before n space).val.span n
    (allocateScalarSpan before n space).val.length_eq read xs hxs

theorem projectRetainedScalarArray_cost {capacity : ℕ} {α β : Type} (kind : ScalarCell α)
    (read : β→Comp α) (n : ℕ) (xs : List β) (hxs : xs.length=n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+n≤capacity) :
    (projectRetainedScalarArray kind read n xs hxs before live bounded disjoint space).cost≤
      11*n+2*(xs.map fun x=>(read x).cost).sum+21 :=by
  rw [projectRetainedScalarArray,allocateRetainedScalarArray_cost]
  have h:=mapScalarsInSpan_cost kind (allocateScalarSpan before n space).val.span n
    (allocateScalarSpan before n space).val.length_eq read xs hxs
  change 11+(mapScalarsInSpan kind (allocateScalarSpan before n space).val.span n
    (allocateScalarSpan before n space).val.length_eq read xs hxs).cost≤_
  omega

end SSSP.Primitives
