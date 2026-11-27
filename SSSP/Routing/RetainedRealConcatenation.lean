import SSSP.Routing.RetainedRealRowsCopyProperties
import SSSP.Primitives.RetainedScalarGeneration

/-! Forward concatenation into a fresh owned real column. `total` is a word
returned by the counted row-prefix scan; its equation is erased evidence.
No flattened list, native list length, or row search is executed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def initializeConcatenatedRealRows {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (total : ℕ) (totalEq : total=rows.flattened.length)
    (span : ScalarSpan capacity) (_lengthEq : span.length=total) :
    Comp (InitializedScalarArray ℝ total) :=by
  let count:=Comp.emit .wordAdd (rows.headers.span.length+0)
  have countEq : count.val=B :=by simpa only [count,Comp.emit_val,Nat.add_zero] using rows.headers.span_length_eq
  let rowCursor:=Comp.emit .wordAdd (0:ℕ)
  let targetCursor:=Comp.emit .wordAdd (0:ℕ)
  let seed:=Array.replicate total (0:ℝ)
  have size : seed.size=total :=by simp only [seed,Array.size_replicate]
  have targetEq : targetCursor.val=realRowPrefix rows rowCursor.val :=by simp [targetCursor,rowCursor,realRowPrefix]
  let run:=copyRetainedRealRows rows span.payload count.val rowCursor.val targetCursor.val seed size
    (by change 0+count.val=B;omega) targetEq totalEq
  have correct:=copyRetainedRealRows_correct rows span.payload count.val rowCursor.val targetCursor.val seed size
    (by change 0+count.val=B;omega) targetEq totalEq
    (by intro i hi impossible;change i<0 at impossible;omega)
  have initialized : InitializedScalarPrefix run.val.1.toList run.val.1 total :=by
    refine ⟨by simpa only [Array.length_toList] using correct.1,by change total≤run.val.1.size;rw [correct.1],?_⟩
    intro i hi
    simp only [Array.getElem_toList]
  exact ⟨{cells:=run.val.1,size_eq:=correct.1,initialized:=initialized},
    count.trace++rowCursor.trace++targetCursor.trace++[Op.call]++run.trace⟩

theorem initializeConcatenatedRealRows_at {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (total : ℕ) (totalEq : total=rows.flattened.length)
    (span : ScalarSpan capacity) (lengthEq : span.length=total) (i : Fin total) :
    (initializeConcatenatedRealRows rows total totalEq span lengthEq).val.cells[i.val]'
      (by rw [(initializeConcatenatedRealRows rows total totalEq span lengthEq).val.size_eq];exact i.isLt)=
      (rows.flattened[i.val]?).getD 0 :=by
  have ready:=copyRetainedRealRows_correct rows span.payload (rows.headers.span.length+0) 0 0
    (Array.replicate total (0:ℝ)) (by simp) (by simpa using rows.headers.span_length_eq)
    (by simp [realRowPrefix]) totalEq (by intro j hj impossible;omega)
  exact ready.2.2 i.val (by rw [ready.1];exact i.isLt)

theorem initializeConcatenatedRealRows_cost {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (total : ℕ) (totalEq : total=rows.flattened.length)
    (span : ScalarSpan capacity) (lengthEq : span.length=total) :
    (initializeConcatenatedRealRows rows total totalEq span lengthEq).cost≤15*B+17*total+6 :=by
  have copied:=copyRetainedRealRows_cost rows span.payload (rows.headers.span.length+0) 0 0
    (Array.replicate total (0:ℝ)) (by simp) (by simpa using rows.headers.span_length_eq)
    (by simp [realRowPrefix]) totalEq
  unfold initializeConcatenatedRealRows
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  simp only [Comp.cost,Nat.sub_zero] at copied
  have countEq:=rows.headers.span_length_eq
  omega

noncomputable def buildRetainedRealConcatenation {capacity B : ℕ}
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (rows : RetainedRealRows capacity B live) (total : ℕ) (totalEq : total=rows.flattened.length)
    (space : before.cursor+3+total≤capacity) : Comp (RetainedScalarAllocation ℝ total before live) :=
  allocateRetainedScalarArray .real before live bounded disjoint total space
    (fun span lengthEq=>initializeConcatenatedRealRows rows total totalEq span lengthEq)

@[simp] theorem buildRetainedRealConcatenation_at {capacity B : ℕ}
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (rows : RetainedRealRows capacity B live) (total : ℕ) (totalEq : total=rows.flattened.length)
    (space : before.cursor+3+total≤capacity) (i : Fin total) :
    (buildRetainedRealConcatenation before live bounded disjoint rows total totalEq space).val.table.cells[i.val]'
      (by rw [(buildRetainedRealConcatenation before live bounded disjoint rows total totalEq space).val.table.size_eq];exact i.isLt)=
      (rows.flattened[i.val]?).getD 0 :=by
  unfold buildRetainedRealConcatenation allocateRetainedScalarArray
  exact initializeConcatenatedRealRows_at rows total totalEq
    (allocateScalarSpan before total space).val.span (allocateScalarSpan before total space).val.length_eq i

theorem buildRetainedRealConcatenation_cost {capacity B : ℕ}
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (rows : RetainedRealRows capacity B live) (total : ℕ) (totalEq : total=rows.flattened.length)
    (space : before.cursor+3+total≤capacity) :
    (buildRetainedRealConcatenation before live bounded disjoint rows total totalEq space).cost≤15*B+17*total+17 :=by
  unfold buildRetainedRealConcatenation
  rw [allocateRetainedScalarArray_cost]
  have body:=initializeConcatenatedRealRows_cost rows total totalEq
    (allocateScalarSpan before total space).val.span (allocateScalarSpan before total space).val.length_eq
  omega

end SSSP.Routing
