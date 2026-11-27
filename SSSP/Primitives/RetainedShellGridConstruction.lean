import SSSP.Primitives.RetainedScalarGeneration
import SSSP.Model.ControlPrimitives

/-! A geometric grid is written forward into one fixed span. Only its current
real value and cursor survive a tail transition; there is no deferred prefix
stack and no Array.push or hidden real exponentiation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

private noncomputable def shellGridInto (logBase n base fuel cursor : ℕ) (current : ℝ)
    (out : Array ℝ) (size : out.size=n) (budget : cursor+fuel=n) : Comp (Array ℝ×ℝ) :=
  Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
  if stopped : guard.val=true then Comp.pure (out,current) else
    have positive : 0<fuel :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let next:=Comp.doubleReal logBase current
    let address:=Comp.emit .wordAdd (base+cursor)
    let offset:=Comp.emit .wordSub (address.val-base)
    have index : offset.val=cursor :=Nat.add_sub_cancel_left _ _
    let stored:=Comp.emit .arrayWrite (address.val,out.set offset.val next.val (by rw [index,size];omega))
    let nextCursor:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    let run:=shellGridInto logBase n base remaining.val nextCursor.val next.val stored.val.2
      (by simp only [stored,Comp.emit_val,Array.size_set,size]) (by change cursor+1+(fuel-1)=n;omega)
    ⟨run.val,next.trace++address.trace++offset.trace++stored.trace++nextCursor.trace++remaining.trace++[.call]++run.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

private theorem shellGridInto_cost (logBase n base fuel cursor : ℕ) (current : ℝ)
    (out : Array ℝ) (size : out.size=n) (budget : cursor+fuel=n) :
    (shellGridInto logBase n base fuel cursor current out size budget).cost≤(5*logBase+10)*fuel+2 :=by
  induction fuel generalizing cursor current out with
  | zero=>rw [shellGridInto];simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [shellGridInto,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    have rest:=ih (cursor+1) (Comp.doubleReal logBase current).val
      (out.set cursor (Comp.doubleReal logBase current).val (by omega)) (by simp [size]) (by omega)
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    have doubled:=Comp.doubleReal_cost logBase current
    unfold Comp.cost at rest doubled
    rw [Nat.mul_succ]
    omega

private theorem shellGridInto_correct (logBase n base fuel cursor : ℕ) (anchor current : ℝ)
    (out : Array ℝ) (size : out.size=n) (budget : cursor+fuel=n) (positive : 0<cursor)
    (currentEq : current=anchor*((2:ℝ)^logBase)^(cursor-1))
    (old : ∀i,∀hi : i<out.size,i<cursor → out[i]'hi=anchor*((2:ℝ)^logBase)^i) :
    let run:=(shellGridInto logBase n base fuel cursor current out size budget).val
    run.1.size=n ∧run.2=anchor*((2:ℝ)^logBase)^(n-1) ∧
      ∀i,∀hi : i<run.1.size,run.1[i]'hi=anchor*((2:ℝ)^logBase)^i :=by
  induction fuel generalizing cursor current out with
  | zero=>
    rw [shellGridInto]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
    have done : cursor=n :=by omega
    exact ⟨size,by simpa [done] using currentEq,fun i hi=>old i hi (by omega)⟩
  | succ fuel ih=>
    rw [shellGridInto]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    have nextValue : (Comp.doubleReal logBase current).val=anchor*((2:ℝ)^logBase)^cursor :=by
      have step : ((2:ℝ)^logBase)^cursor=(((2:ℝ)^logBase)^(cursor-1))*((2:ℝ)^logBase) :=by
        calc _=(((2:ℝ)^logBase)^(cursor-1+1)):=congrArg (fun exponent=>((2:ℝ)^logBase)^exponent) (by omega)
             _=_:=pow_succ _ _
      rw [Comp.doubleReal_val,currentEq,step]
      ring
    apply ih
    · omega
    · simpa only [Nat.add_sub_cancel] using nextValue
    · intro i hi written
      by_cases same : i=cursor
      · subst i
        simpa only [Array.getElem_set,ite_true] using nextValue
      · have before : i<cursor :=by omega
        simpa [Array.getElem_set,same,Ne.symm same] using old i (by simpa using hi) before

/-- Initialize the given span, exposing a full value certificate only after
all stores have executed. The reserved fallback is never read. -/
private noncomputable def initializeShellSpan {capacity : ℕ} (logBase : ℕ) (anchor : ℝ)
    (count n : ℕ) (nEq : n=count+1) (span : ScalarSpan capacity) (lengthEq : span.length=n) :
    Comp {out : InitializedScalarArray ℝ n //∀i : Fin n,out.cells[i.val]'
      (by rw [out.size_eq];exact i.isLt)=anchor*((2:ℝ)^logBase)^i.val} :=by
  let first:=Comp.emit .realCopy anchor
  let address:=Comp.emit .wordAdd (span.payload+0)
  let offset:=Comp.emit .wordSub (address.val-span.payload)
  have index : offset.val=0 :=by simp [offset,address,Comp.emit_val]
  have positive : 0<span.length :=by rw [lengthEq,nEq];omega
  let stored:=Comp.emit .arrayWrite (address.val,(Array.replicate span.length first.val).set offset.val first.val
    (by simp only [Array.size_replicate];rw [index];exact positive))
  let cursor:=Comp.emit .wordAdd (0+1)
  have size : stored.val.2.size=n :=by simp only [stored,Comp.emit_val,Array.size_set,Array.size_replicate];exact lengthEq
  have budget : cursor.val+count=n :=by change 1+count=n;omega
  let run:=shellGridInto logBase n span.payload count cursor.val first.val stored.val.2 size budget
  have ready:=shellGridInto_correct logBase n span.payload count cursor.val anchor first.val stored.val.2 size budget
    (by change 0<1;omega) (by simp [first,cursor,Comp.emit_val]) (by
      intro i hi written
      have zero : i=0 :=by change i<1 at written;omega
      subst i
      simp [stored,offset,address,first,Comp.emit_val])
  have view : run.val.1.toList=(List.finRange n).map (fun i=>anchor*((2:ℝ)^logBase)^i.val) :=by
    apply List.ext_getElem
    · simpa using ready.1
    · intro i hi hj
      simpa using ready.2.2 i (by simpa using hi)
  have initialized : InitializedScalarPrefix run.val.1.toList run.val.1 n :=by
    have complete : InitializedScalarPrefix ((List.finRange n).map (fun i=>anchor*((2:ℝ)^logBase)^i.val)) run.val.1 n :=by
      refine ⟨by simpa using ready.1,by simp,?_⟩
      intro i hi
      simpa using ready.2.2 i (by rw [ready.1];simpa using hi)
    rw [view]
    exact complete
  exact ⟨⟨⟨run.val.1,ready.1,initialized⟩,fun i=>ready.2.2 i.val (by rw [ready.1];exact i.isLt)⟩,
    first.trace++address.trace++offset.trace++stored.trace++cursor.trace++[.call]++run.trace⟩

private theorem initializeShellSpan_cost {capacity : ℕ} (logBase : ℕ) (anchor : ℝ)
    (count n : ℕ) (nEq : n=count+1) (span : ScalarSpan capacity) (lengthEq : span.length=n) :
    (initializeShellSpan logBase anchor count n nEq span lengthEq).cost≤(5*logBase+10)*count+8 :=by
  unfold initializeShellSpan
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  have run:=shellGridInto_cost logBase n span.payload count 1 anchor
    ((Array.replicate span.length anchor).set 0 anchor (by simp [lengthEq,nEq]))
    (by simp [lengthEq]) (by omega)
  unfold Comp.cost at run
  simp only [Nat.add_zero,Nat.zero_add,Nat.sub_self]
  omega

structure RetainedShellGridAllocation {capacity : ℕ} (logBase : ℕ) (anchor : ℝ) (count : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  allocation : RetainedScalarAllocation ℝ (count+1) before live
  countWord : ℕ
  count_eq : countWord=count
  last : ℝ
  grid_exact : ∀i : Fin (count+1),allocation.table.cells[i.val]'
    (by rw [allocation.table.size_eq];exact i.isLt)=anchor*((2:ℝ)^logBase)^i.val
  last_exact : last=anchor*((2:ℝ)^logBase)^count

noncomputable def buildRetainedShellGrid {capacity : ℕ} (logBase : ℕ) (anchor : ℝ) (count : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+(count+1)≤capacity) :
    Comp (RetainedShellGridAllocation logBase anchor count before live) :=by
  let total:=Comp.emit .wordAdd (count+1)
  let allocation:=allocateRetainedScalarArray .real before live bounded disjoint total.val
    (by exact space) (fun span lengthEq=>
      let initialized:=initializeShellSpan logBase anchor count total.val rfl span lengthEq
      ⟨initialized.val.val,initialized.trace⟩)
  have exactValues (i : Fin (count+1)) : allocation.val.table.cells[i.val]'
      (by rw [allocation.val.table.size_eq];exact i.isLt)=anchor*((2:ℝ)^logBase)^i.val :=by
    exact (initializeShellSpan logBase anchor count total.val rfl
      (allocateScalarSpan before total.val space).val.span
      (allocateScalarSpan before total.val space).val.length_eq).val.property i
  let lastIndex:=Comp.emit .wordSub (allocation.val.table.span.length-1)
  have lastEq : lastIndex.val=count :=by
    change allocation.val.table.span.length-1=count
    rw [allocation.val.table.span_length_eq]
    change count+1-1=count
    omega
  let last:=readRetainedScalar allocation.val.table allocation.val.owned ⟨lastIndex.val,by rw [lastEq];change count<count+1;omega⟩
  have lastValue : last.val=anchor*((2:ℝ)^logBase)^count :=by
    calc _=allocation.val.table.cells[lastIndex.val]'(by rw [allocation.val.table.size_eq,lastEq];change count<count+1;omega) :=
            readRetainedScalar_val _ _ _
         _=anchor*((2:ℝ)^logBase)^lastIndex.val:=exactValues ⟨lastIndex.val,by rw [lastEq];omega⟩
         _=_:=by rw [lastEq]
  exact ⟨{
    allocation:=allocation.val
    countWord:=lastIndex.val
    count_eq:=lastEq
    last:=last.val
    grid_exact:=exactValues
    last_exact:=lastValue },total.trace++allocation.trace++lastIndex.trace++last.trace⟩

theorem buildRetainedShellGrid_cost {capacity : ℕ} (logBase : ℕ) (anchor : ℝ) (count : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+(count+1)≤capacity) :
    (buildRetainedShellGrid logBase anchor count before live bounded disjoint space).cost≤
      (5*logBase+10)*count+25 :=by
  unfold buildRetainedShellGrid
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_singleton]
  have initialized:=initializeShellSpan_cost logBase anchor count (count+1) rfl
    (allocateScalarSpan before (count+1) space).val.span
    (allocateScalarSpan before (count+1) space).val.length_eq
  have allocated:=allocateRetainedScalarArray_cost .real before live bounded disjoint (count+1) space
    (fun span lengthEq=>
      let initialized:=initializeShellSpan logBase anchor count (count+1) rfl span lengthEq
      ⟨initialized.val.val,initialized.trace⟩)
  have lastRead : ∀(table : RetainedScalarArray capacity ℝ (count+1))
      (permission : ScalarArrayOwnership (table.span::live) table) (i : Fin (count+1)),
      (readRetainedScalar table permission i).cost=4 :=fun table permission i=>readRetainedScalar_cost _ _ _
  simp only [Comp.cost] at initialized allocated
  simp only [readRetainedScalar, Comp.emit, List.length_append, List.length_cons, List.length_nil]
  omega


end SSSP.Primitives
