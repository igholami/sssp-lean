import SSSP.Auxiliary.RetainedWidthRowJoinCost
import SSSP.Auxiliary.RetainedWidthRowJoinSemantics
import SSSP.Auxiliary.StoredJoinHandle
import SSSP.Primitives.RetainedScalarTransport

/-! Concrete pair-key readers and join entry for two owned scalar columns.
The input descriptors provide the actual request/row counts. Equality casts
change dependent indices only; the join runs with the returned count words. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives

structure RetainedPairColumns (capacity firstCount secondCount length : ℕ)
    (live : List (ScalarSpan capacity)) where
  firstWord : ℕ
  secondWord : ℕ
  firstWord_eq : firstWord=firstCount
  secondWord_eq : secondWord=secondCount
  first : RetainedScalarArray capacity (Fin firstCount) length
  second : RetainedScalarArray capacity (Fin secondCount) length
  first_owned : ScalarArrayOwnership live first
  second_owned : ScalarArrayOwnership live second

namespace RetainedPairColumns
variable {capacity firstCount secondCount requests rows : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def readFirst (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live)
    (handle : Fin (requests+rows)) : Comp (Fin firstCount) :=
  StoredJoinHandle.readKey (readRetainedScalar request.first request.first_owned)
    (readRetainedScalar row.first row.first_owned) handle

@[inline] def readSecond (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live)
    (handle : Fin (requests+rows)) : Comp (Fin secondCount) :=
  StoredJoinHandle.readKey (readRetainedScalar request.second request.second_owned)
    (readRetainedScalar row.second row.second_owned) handle

theorem readFirst_cost (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live) (handle : Fin (requests+rows)) :
    (request.readFirst row handle).cost≤8 :=by
  exact StoredJoinHandle.readKey_cost _ _ handle 4 4
    (fun _=>le_of_eq (readRetainedScalar_cost _ _ _)) (fun _=>le_of_eq (readRetainedScalar_cost _ _ _))

theorem readSecond_cost (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live) (handle : Fin (requests+rows)) :
    (request.readSecond row handle).cost≤8 :=by
  exact StoredJoinHandle.readKey_cost _ _ handle 4 4
    (fun _=>le_of_eq (readRetainedScalar_cost _ _ _)) (fun _=>le_of_eq (readRetainedScalar_cost _ _ _))

@[inline] def castShape {k l n k' l' m : ℕ}
    (columns : RetainedPairColumns capacity k l n live)
    (sameFirst : k=k') (sameSecond : l=l') (sameLength : n=m) :
    RetainedPairColumns capacity k' l' m live :=by
  subst k'
  subst l'
  subst m
  exact columns

end RetainedPairColumns
namespace RetainedPairColumnJoin
open RetainedWidthRowJoin
variable {capacity firstCount secondCount requests rows : ℕ} {live : List (ScalarSpan capacity)}

@[inline] private noncomputable def atCounts (requestWord rowWord firstWord secondWord : ℕ)
    (request_eq : requestWord=requests) (row_eq : rowWord=rows)
    (first_eq : firstWord=firstCount) (second_eq : secondWord=secondCount)
    (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live)
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity) :
    Comp (Allocation requests before live) :=by
  let requestActual:=request.castShape first_eq.symm second_eq.symm request_eq.symm
  let rowActual:=row.castShape first_eq.symm second_eq.symm row_eq.symm
  let run:=RetainedWidthRowJoin.build requestWord rowWord firstWord secondWord before live bounded disjoint
    (requestActual.readFirst rowActual) (requestActual.readSecond rowActual) (by rw [request_eq,row_eq,first_eq,second_eq];exact space)
  exact request_eq ▸run

private theorem atCounts_eq (requestWord rowWord firstWord secondWord : ℕ)
    (request_eq : requestWord=requests) (row_eq : rowWord=rows)
    (first_eq : firstWord=firstCount) (second_eq : secondWord=secondCount)
    (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live)
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity) :
    atCounts requestWord rowWord firstWord secondWord request_eq row_eq first_eq second_eq before bounded disjoint request row space=
      RetainedWidthRowJoin.build requests rows firstCount secondCount before live bounded disjoint
        (request.readFirst row) (request.readSecond row) space :=by
  subst requestWord
  subst rowWord
  subst firstWord
  subst secondWord
  rfl

noncomputable def build (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live)
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity) :
    Comp (Allocation requests before live) :=by
  let requestCount:=Comp.emit .wordAdd (request.first.span.length+0)
  let rowCount:=Comp.emit .wordAdd (row.first.span.length+0)
  let firstCountWord:=Comp.emit .wordAdd (request.firstWord+0)
  let secondCountWord:=Comp.emit .wordAdd (request.secondWord+0)
  have request_eq : requestCount.val=requests :=by simpa only [requestCount,Comp.emit_val,Nat.add_zero] using request.first.span_length_eq
  have row_eq : rowCount.val=rows :=by simpa only [rowCount,Comp.emit_val,Nat.add_zero] using row.first.span_length_eq
  have first_eq : firstCountWord.val=firstCount :=by simpa only [firstCountWord,Comp.emit_val,Nat.add_zero] using request.firstWord_eq
  have second_eq : secondCountWord.val=secondCount :=by simpa only [secondCountWord,Comp.emit_val,Nat.add_zero] using request.secondWord_eq
  let run:=Comp.invoke fun _=>atCounts requestCount.val rowCount.val firstCountWord.val secondCountWord.val request_eq row_eq first_eq second_eq before bounded disjoint request row space
  exact {val:=run.val,trace:=requestCount.trace++rowCount.trace++firstCountWord.trace++secondCountWord.trace++run.trace}

@[simp] theorem build_val (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live)
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity) :
    (build before bounded disjoint request row space).val=
      (RetainedWidthRowJoin.build requests rows firstCount secondCount before live bounded disjoint
        (request.readFirst row) (request.readSecond row) space).val :=by
  unfold build
  simp only [Comp.invoke_val,atCounts_eq]

theorem build_cost (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live)
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity) :
    (build before bounded disjoint request row space).cost≤
      272*(requests+rows)+8*requests+19*(firstCount+secondCount)+325 :=by
  have bound:=RetainedWidthRowJoin.build_cost requests rows firstCount secondCount before live bounded disjoint
    (request.readFirst row) (request.readSecond row) space 8 8
    (request.readFirst_cost row) (request.readSecond_cost row)
  unfold build
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Comp.invoke_trace,atCounts_eq]
  change 1+1+1+1+(1+(RetainedWidthRowJoin.build requests rows firstCount secondCount before live bounded disjoint
    (request.readFirst row) (request.readSecond row) space).cost)≤_
  omega

theorem build_correct (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (request : RetainedPairColumns capacity firstCount secondCount requests live)
    (row : RetainedPairColumns capacity firstCount secondCount rows live)
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity)
    (presence : ∀i : Fin requests,∃j : Fin rows,
      StoredJoinRanges.KeyCompatible (fun h=>(some (request.readFirst row h).val,some (request.readSecond row h).val)) i j) :
    ∀i : Fin requests,∃j : Fin rows,
      StoredJoinRanges.pointerView (build before bounded disjoint request row space).val.pointers i=j.val+1 ∧
      StoredJoinRanges.KeyCompatible (fun h=>(some (request.readFirst row h).val,some (request.readSecond row h).val)) i j :=by
  rw [build_val]
  exact RetainedWidthRowJoin.build_correct requests rows firstCount secondCount before live bounded disjoint
    (request.readFirst row) (request.readSecond row) space presence

end RetainedPairColumnJoin
end SSSP.Auxiliary
