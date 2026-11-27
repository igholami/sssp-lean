import SSSP.Routing.RetainedRealRows
import SSSP.Model.ControlPrimitives

/-! Prefix offsets read actual stored row lengths and write a reserved word
column. The total register is returned together with that column. Lists and
sums below describe the output and are never runtime routing computations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

def realRowPrefix {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (cursor : ℕ) : ℕ :=
  (((List.finRange B).take cursor).map rows.length).sum

theorem realRowPrefix_le_total {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (cursor : ℕ) :
    realRowPrefix rows cursor≤((List.finRange B).map rows.length).sum :=by
  have decomposition : ((List.finRange B).map rows.length).sum=
      realRowPrefix rows cursor+(((List.finRange B).drop cursor).map rows.length).sum :=by
    unfold realRowPrefix
    rw [←List.sum_append,←List.map_append,List.take_append_drop]
  omega

/-- Width ingredients for an actual loop state with its preserved prefix and
cursor invariants. The full caller derives totalFit from its output capacity. -/
theorem realRowPrefix_register_bounds {W capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (span : ScalarSpan capacity) (lengthEq : span.length=B)
    (fuel cursor offset : ℕ) (budget : cursor+fuel=B) (offsetEq : offset=realRowPrefix rows cursor)
    (totalFit : ((List.finRange B).map rows.length).sum<2^W) (addressFit : capacity<2^W) :
    fuel<2^W ∧cursor<2^W ∧offset<2^W ∧(0<fuel→span.payload+cursor<2^W) :=by
  have prefixBound:=realRowPrefix_le_total rows cursor
  have length:=span.limit_eq
  have cap:=span.limit_le
  have payload:=span.payload_eq
  omega

theorem realRowPrefix_succ {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (cursor : ℕ) (bound : cursor<B) :
    realRowPrefix rows (cursor+1)=realRowPrefix rows cursor+rows.length ⟨cursor,bound⟩ :=by
  unfold realRowPrefix
  rw [List.take_add_one, List.map_append,List.sum_append]
  simp [bound]

private noncomputable def prefixRealRowLoop {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (base : ℕ)
    (fuel cursor offset : ℕ) (out : Array ℕ) (size : out.size=B) (budget : cursor+fuel=B) :
    Comp (Array ℕ×ℕ) :=
  Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
  if stopped : guard.val=true then Comp.pure (out,offset) else
    have positive : 0<fuel :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let address:=Comp.emit .wordAdd (base+cursor)
    let localIndex:=Comp.emit .wordSub (address.val-base)
    have indexEq : localIndex.val=cursor :=Nat.add_sub_cancel_left _ _
    have bound : localIndex.val<B :=by rw [indexEq];omega
    let length:=rows.readSize ⟨localIndex.val,bound⟩
    let stored:=Comp.emit .arrayWrite (address.val,out.set localIndex.val offset (by rw [size];exact bound))
    let nextOffset:=Comp.emit .wordAdd (offset+length.val)
    let nextCursor:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    let rest:=prefixRealRowLoop rows base remaining.val nextCursor.val nextOffset.val stored.val.2
      (by simp only [stored,Comp.emit_val,Array.size_set,size]) (by change cursor+1+(fuel-1)=B;omega)
    ⟨rest.val,address.trace++localIndex.trace++length.trace++stored.trace++nextOffset.trace++
      nextCursor.trace++remaining.trace++[.call]++rest.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

private theorem prefixRealRowLoop_correct {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (base fuel cursor offset : ℕ)
    (out : Array ℕ) (size : out.size=B) (budget : cursor+fuel=B)
    (offsetEq : offset=realRowPrefix rows cursor)
    (old : ∀i,∀hi : i<out.size,i<cursor → out[i]'hi=realRowPrefix rows i) :
    let result:=(prefixRealRowLoop rows base fuel cursor offset out size budget).val
    result.1.size=B ∧result.2=realRowPrefix rows B ∧
      ∀i,∀hi : i<result.1.size,result.1[i]'hi=realRowPrefix rows i :=by
  induction fuel generalizing cursor offset out with
  | zero=>
    rw [prefixRealRowLoop]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
    have full : cursor=B :=by omega
    exact ⟨size,by simpa [full] using offsetEq,fun i hi=>old i hi (by omega)⟩
  | succ fuel ih=>
    rw [prefixRealRowLoop]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,RetainedRealRows.readSize_val,
      Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    apply ih
    · rw [realRowPrefix_succ rows cursor (by omega),offsetEq]
    · intro i hi before
      by_cases same : i=cursor
      · subst i
        simp [Array.getElem_set,offsetEq]
      · have prior : i<cursor :=by omega
        simpa [Array.getElem_set,same,Ne.symm same] using old i (by simpa using hi) prior

private theorem prefixRealRowLoop_cost {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (base fuel cursor offset : ℕ)
    (out : Array ℕ) (size : out.size=B) (budget : cursor+fuel=B) :
    (prefixRealRowLoop rows base fuel cursor offset out size budget).cost≤15*fuel+2 :=by
  induction fuel generalizing cursor offset out with
  | zero=>
    rw [prefixRealRowLoop]
    simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [prefixRealRowLoop,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    have rest:=ih (cursor+1) (offset+rows.length ⟨cursor,by omega⟩)
      (out.set cursor offset (by omega)) (by simp [size]) (by omega)
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    have length:=(RetainedRealRows.readSize_cost rows ⟨cursor,by omega⟩)
    simp only [Comp.cost] at rest length
    simp only [RetainedRealRows.readSize_val]
    omega

structure RetainedRealRowPrefixData {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (before : ScalarArena capacity) where
  allocation : RetainedScalarAllocation ℕ B before live
  total : ℕ
  offsets_eq : ∀i : Fin B,allocation.table.cells[i.val]'
    (by rw [allocation.table.size_eq];exact i.isLt)=realRowPrefix rows i.val
  total_eq : total=((List.finRange B).map rows.length).sum


def RetainedRealRowPrefixData.readOffset {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    {rows : RetainedRealRows capacity B live} {before : ScalarArena capacity}
    (data : RetainedRealRowPrefixData rows before) (i : Fin B) : Comp ℕ :=
  readRetainedScalar data.allocation.table data.allocation.owned i

@[simp] theorem RetainedRealRowPrefixData.readOffset_val {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    {rows : RetainedRealRows capacity B live} {before : ScalarArena capacity}
    (data : RetainedRealRowPrefixData rows before) (i : Fin B) :
    (data.readOffset i).val=realRowPrefix rows i.val :=
  (readRetainedScalar_val _ _ _).trans (data.offsets_eq i)

@[simp] theorem RetainedRealRowPrefixData.readOffset_cost {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    {rows : RetainedRealRows capacity B live} {before : ScalarArena capacity}
    (data : RetainedRealRowPrefixData rows before) (i : Fin B) :
    (data.readOffset i).cost=4 :=readRetainedScalar_cost _ _ _

/-- The count comes from the loaded pointer-column descriptor. The initializer
writes every offset exactly once and returns its actual sum register. -/
noncomputable def buildRetainedRealRowPrefixes {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (before : ScalarArena capacity)
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+B≤capacity) : Comp (RetainedRealRowPrefixData rows before) :=by
  let count:=Comp.emit .wordAdd (rows.headers.span.length+0)
  have countEq : count.val=B :=by simpa only [count,Comp.emit_val,Nat.add_zero] using rows.headers.span_length_eq
  let reserved:=allocateScalarSpan before count.val (by rw [countEq];exact space)
  let cursor:=Comp.emit .wordAdd (0:ℕ)
  let initialOffset:=Comp.emit .wordAdd (0:ℕ)
  let seed:=Array.replicate count.val 0
  have seedSize : seed.size=B :=by simp only [seed,Array.size_replicate,countEq]
  let run:=prefixRealRowLoop rows reserved.val.span.payload count.val cursor.val initialOffset.val seed
    seedSize (by change 0+count.val=B;omega)
  have ready:=prefixRealRowLoop_correct rows reserved.val.span.payload count.val cursor.val initialOffset.val seed
    seedSize (by change 0+count.val=B;omega)
    (by simp [initialOffset,cursor,realRowPrefix,Comp.emit_val])
    (by intro i hi impossible;exact False.elim (Nat.not_lt_zero i impossible))
  have view : run.val.1.toList=(List.finRange B).map (fun i=>realRowPrefix rows i.val) :=by
    apply List.ext_getElem
    · simpa using ready.1
    · intro i hi hj
      simpa using ready.2.2 i (by simpa using hi)
  have initialized : InitializedScalarPrefix run.val.1.toList run.val.1 B :=by
    have complete : InitializedScalarPrefix ((List.finRange B).map (fun i=>realRowPrefix rows i.val)) run.val.1 B :=by
      refine ⟨by simpa using ready.1,by simp,?_⟩
      intro i hi
      simpa using ready.2.2 i (by rw [ready.1];simpa using hi)
    rw [view]
    exact complete
  have oldBefore : ∀span∈live,span.limit≤reserved.val.span.header :=by
    intro span member
    rw [reserved.val.header_eq]
    exact bounded span member
  have framed : (reserved.val.span::live).Pairwise ScalarSpan.Disjoint :=by
    apply List.pairwise_cons.mpr
    exact ⟨fun span member=>Or.inr (oldBefore span member),disjoint⟩
  let table : RetainedScalarArray capacity ℕ B:={
    span:=reserved.val.span
    span_length_eq:=reserved.val.length_eq.trans countEq
    cells:=run.val.1
    size_eq:=ready.1
    scalar:=⟨.word⟩
    initialized:=initialized }
  let allocation : RetainedScalarAllocation ℕ B before live:={
    after:=reserved.val.after
    table:=table
    header_eq:=reserved.val.header_eq
    cursor_eq:=reserved.val.cursor_eq
    owned:=⟨List.mem_cons_self,framed⟩
    old_before:=oldBefore }
  exact ⟨{
    allocation:=allocation
    total:=run.val.2
    offsets_eq:=fun i=>ready.2.2 i.val (by rw [ready.1];exact i.isLt)
    total_eq:=by
      have full : realRowPrefix rows B=((List.finRange B).map rows.length).sum :=by
        unfold realRowPrefix
        rw [List.take_of_length_le (by simp)]
      exact ready.2.1.trans full },
    count.trace++[.call]++reserved.trace++cursor.trace++initialOffset.trace++[.call]++run.trace⟩

theorem buildRetainedRealRowPrefixes_cost {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (before : ScalarArena capacity)
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+B≤capacity) :
    (buildRetainedRealRowPrefixes rows before bounded disjoint space).cost≤15*B+16 :=by
  unfold buildRetainedRealRowPrefixes
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  have countEq : rows.headers.span.length=B :=rows.headers.span_length_eq
  have reservedCost:=allocateScalarSpan_cost before (rows.headers.span.length+0) (by rw [countEq];simpa using space)
  have runCost:=prefixRealRowLoop_cost rows
    (allocateScalarSpan before (rows.headers.span.length+0) (by rw [countEq];simpa using space)).val.span.payload
    (rows.headers.span.length+0) 0 0 (Array.replicate (rows.headers.span.length+0) 0)
    (by simp [countEq]) (by simp [countEq])
  simp only [Comp.cost] at reservedCost runCost
  omega

end SSSP.Routing
