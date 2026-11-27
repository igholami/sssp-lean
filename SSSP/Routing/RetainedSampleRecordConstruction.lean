import SSSP.Routing.RetainedSampleRecordColumns
import SSSP.Primitives.RetainedScalarGeneration

/-! Materialize sample records as four disjoint scalar columns. Each source
read is executed; the four projections are register aliases, not free map
passes. The surrounding caller chooses and retains the source addresses and
threads the complete live inventory into this constructor. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedSampleRecordConstruction {capacity : ℕ} (G : PivotGraph) (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  original : RetainedScalarAllocation (Fin G.M) n before live
  source : RetainedScalarAllocation (Fin G.t) n original.after (original.table.span::live)
  target : RetainedScalarAllocation (Fin G.t) n source.after (source.table.span::original.table.span::live)
  weight : RetainedScalarAllocation ℝ n target.after
    (target.table.span::source.table.span::original.table.span::live)

namespace RetainedSampleRecordConstruction
variable {capacity n : ℕ} {G : PivotGraph} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

def columns (out : RetainedSampleRecordConstruction G n before live) :
    RetainedSampleRecordColumns capacity G n
      (out.weight.table.span::out.target.table.span::out.source.table.span::out.original.table.span::live) where
  original:=out.original.table
  source:=out.source.table
  target:=out.target.table
  weight:=out.weight.table
  originalOwned:=out.weight.preserveOwnership out.original.table
    (out.target.preserveOwnership out.original.table
      (out.source.preserveOwnership out.original.table out.original.owned))
  sourceOwned:=out.weight.preserveOwnership out.source.table
    (out.target.preserveOwnership out.source.table out.source.owned)
  targetOwned:=out.weight.preserveOwnership out.target.table out.target.owned
  weightOwned:=out.weight.owned

/-- All prior live input spans survive the four sequential allocations. -/
theorem old_before (out : RetainedSampleRecordConstruction G n before live) :
    ∀span∈live,span.limit≤out.weight.after.cursor :=by
  intro span member
  exact out.weight.live_bounded span (by simp [member])

@[simp] theorem cursor (out : RetainedSampleRecordConstruction G n before live) :
    out.weight.after.cursor=before.cursor+4*(3+n) :=by
  rw [out.weight.after_cursor,out.target.after_cursor,out.source.after_cursor,out.original.after_cursor]
  ring

end RetainedSampleRecordConstruction

noncomputable def buildRetainedSampleRecordColumns {capacity : ℕ} (G : PivotGraph)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (n : ℕ) (space : before.cursor+4*(3+n)≤capacity)
    (read : Fin n→Comp (SampledEdgeRecord G)) :
    Comp (RetainedSampleRecordConstruction G n before live) :=by
  let original:=generateRetainedScalarArray (.index G.M) before live bounded disjoint n
    (by omega) (fun i=>let value:=read i;⟨value.val.original,value.trace⟩)
  let source:=generateRetainedScalarArray (.index G.t) original.val.after
    (original.val.table.span::live) original.val.live_bounded original.val.owned.2 n
    (by have cursor:=original.val.after_cursor;omega)
    (fun i=>let value:=read i;⟨value.val.source,value.trace⟩)
  let target:=generateRetainedScalarArray (.index G.t) source.val.after
    (source.val.table.span::original.val.table.span::live) source.val.live_bounded source.val.owned.2 n
    (by have c1:=original.val.after_cursor;have c2:=source.val.after_cursor;omega)
    (fun i=>let value:=read i;⟨value.val.target,value.trace⟩)
  let weight:=generateRetainedScalarArray .real target.val.after
    (target.val.table.span::source.val.table.span::original.val.table.span::live)
    target.val.live_bounded target.val.owned.2 n
    (by have c1:=original.val.after_cursor;have c2:=source.val.after_cursor;have c3:=target.val.after_cursor;omega)
    (fun i=>let value:=read i;⟨value.val.weight,value.trace⟩)
  exact ⟨⟨original.val,source.val,target.val,weight.val⟩,
    original.trace++source.trace++target.trace++weight.trace⟩

@[simp] theorem buildRetainedSampleRecordColumns_at {capacity : ℕ} (G : PivotGraph)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (n : ℕ) (space : before.cursor+4*(3+n)≤capacity)
    (read : Fin n→Comp (SampledEdgeRecord G)) (i : Fin n) :
    (buildRetainedSampleRecordColumns G before live bounded disjoint n space read).val.columns.record i=
      (read i).val :=by
  unfold buildRetainedSampleRecordColumns RetainedSampleRecordConstruction.columns RetainedSampleRecordColumns.record
  simp only [generateRetainedScalarArray_at]

theorem buildRetainedSampleRecordColumns_cost {capacity : ℕ} (G : PivotGraph)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (n : ℕ) (space : before.cursor+4*(3+n)≤capacity)
    (read : Fin n→Comp (SampledEdgeRecord G)) (B : ℕ) (body : ∀i,(read i).cost≤B) :
    (buildRetainedSampleRecordColumns G before live bounded disjoint n space read).cost≤
      4*(9+B)*n+60 :=by
  unfold buildRetainedSampleRecordColumns
  simp only [Comp.cost,List.length_append]
  calc
    _ ≤ ((9+B)*n+15)+((9+B)*n+15)+((9+B)*n+15)+((9+B)*n+15) :=by
      apply Nat.add_le_add
      · apply Nat.add_le_add
        · apply Nat.add_le_add
          · exact generateRetainedScalarArray_cost _ _ _ _ _ _ _ _ B body
          · exact generateRetainedScalarArray_cost _ _ _ _ _ _ _ _ B body
        · exact generateRetainedScalarArray_cost _ _ _ _ _ _ _ _ B body
      · exact generateRetainedScalarArray_cost _ _ _ _ _ _ _ _ B body
    _ = _ :=by ring

end SSSP.Routing
