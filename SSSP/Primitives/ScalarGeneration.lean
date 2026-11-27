import SSSP.Primitives.CountedStorage
import SSSP.Primitives.ScalarArena
import SSSP.Model.ControlPrimitives

/-! Generate scalar columns in fixed reserved storage. Callback invocation,
loop tests/dispatch, address arithmetic, stores, counters and recursive calls
are all part of the returned trace. Reservation fallback is unread denotation;
all cells exposed in the result are produced by actual callback executions. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Structural reference used only to prove the full computation equality
below. Its two leading tags denote the zero guard implemented by the actual
program, rather than additional tests selected by a mathematical match. -/
private noncomputable def generateScalarIntoReference {α : Type} (n base : ℕ) (build : Fin n → Comp α) :
    (fuel cursor : ℕ) → (out : Array α) → out.size=n → cursor+fuel=n → Comp (Array α)
  | 0,_,out,_,_=>⟨out,[.wordCmp,.branch]⟩
  | fuel+1,cursor,out,hs,hbudget=>by
    let address:=Comp.emit .wordAdd (cursor+base)
    let offset:=Comp.emit .wordSub (address.val-base)
    have hi : offset.val<n :=by change cursor+base-base<n;omega
    let value:=build ⟨offset.val,hi⟩
    let written:=Comp.emit .arrayWrite (out.set offset.val value.val (by rw [hs];exact hi))
    let next:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub fuel
    let run:=generateScalarIntoReference n base build remaining.val next.val written.val
      (by change (out.set offset.val value.val (by rw [hs];exact hi)).size=n;simpa only [Array.size_set] using hs)
      (by change cursor+1+fuel=n;omega)
    exact ⟨run.val,[.wordCmp,.branch]++address.trace++offset.trace++[.call]++value.trace++
      written.trace++next.trace++remaining.trace++[.call]++run.trace⟩

private noncomputable def generateScalarInto {α : Type} (n base : ℕ) (build : Fin n → Comp α)
    (fuel cursor : ℕ) (out : Array α) (hs : out.size=n) (hbudget : cursor+fuel=n) : Comp (Array α) :=
  Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
  if stopped : guard.val=true then Comp.pure out else
    have positive : 0<fuel :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let address:=Comp.emit .wordAdd (cursor+base)
    let offset:=Comp.emit .wordSub (address.val-base)
    have hi : offset.val<n :=by change cursor+base-base<n;omega
    let value:=build ⟨offset.val,hi⟩
    let written:=Comp.emit .arrayWrite (out.set offset.val value.val (by rw [hs];exact hi))
    let next:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    let run:=generateScalarInto n base build remaining.val next.val written.val
      (by change (out.set offset.val value.val (by rw [hs];exact hi)).size=n;simpa only [Array.size_set] using hs)
      (by change cursor+1+(fuel-1)=n;omega)
    {val:=run.val,trace:=address.trace++offset.trace++[.call]++value.trace++
      written.trace++next.trace++remaining.trace++[.call]++run.trace}
termination_by fuel
decreasing_by change fuel-1<fuel;omega

private theorem generateScalarInto_eq_reference {α : Type} (n base : ℕ) (build : Fin n → Comp α)
    (fuel cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+fuel=n) :
    generateScalarInto n base build fuel cursor out hs hb=
      generateScalarIntoReference n base build fuel cursor out hs hb :=by
  induction fuel generalizing cursor out with
  | zero=>
    rw [generateScalarInto,generateScalarIntoReference]
    simp only [Comp.bind,Comp.wordZeroGuard_val,Comp.wordZeroGuard_trace,decide_true,↓reduceDIte,Comp.pure]
    rfl
  | succ fuel ih=>
    rw [generateScalarInto,generateScalarIntoReference]
    simp only [Comp.bind,Comp.wordZeroGuard_val,Comp.wordZeroGuard_trace,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte]
    have remainingEq : fuel+1-1=fuel :=by omega
    simp only [remainingEq,Comp.emit_val,ih,List.append_assoc]

private theorem generateScalarIntoReference_size {α : Type} (n base : ℕ) (build : Fin n → Comp α)
    (fuel cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+fuel=n) :
    (generateScalarIntoReference n base build fuel cursor out hs hb).val.size=n :=by
  induction fuel generalizing cursor out with
  | zero=>exact hs
  | succ fuel ih=>
    simp only [generateScalarIntoReference,Comp.emit_val]
    apply ih

private theorem generateScalarInto_size {α : Type} (n base : ℕ) (build : Fin n → Comp α)
    (fuel cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+fuel=n) :
    (generateScalarInto n base build fuel cursor out hs hb).val.size=n :=by
  rw [generateScalarInto_eq_reference]
  exact generateScalarIntoReference_size n base build fuel cursor out hs hb

private theorem generateScalarIntoReference_at {α : Type} (n base : ℕ) (build : Fin n → Comp α)
    (fuel cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+fuel=n)
    (i : ℕ) (hi : i<n) :
    (generateScalarIntoReference n base build fuel cursor out hs hb).val[i]'
      (by rw [generateScalarIntoReference_size];exact hi)=
      if before : i<cursor then out[i]'(by omega) else (build ⟨i,hi⟩).val :=by
  induction fuel generalizing cursor out with
  | zero=>
    have before : i<cursor :=by omega
    simp only [generateScalarIntoReference,before,↓reduceDIte]
  | succ fuel ih=>
    simp only [generateScalarIntoReference,Comp.emit_val]
    rw [ih]
    simp only [Nat.add_sub_cancel]
    by_cases before : i<cursor
    · have next : i<cursor+1 :=by omega
      simp only [before,next,↓reduceDIte,Array.getElem_set,show cursor≠i by omega,↓reduceIte]
    · by_cases same : i=cursor
      · subst i
        simp only [Nat.lt_irrefl,show cursor<cursor+1 by omega,↓reduceDIte,Array.getElem_set,↓reduceIte]
      · have after : ¬i<cursor+1 :=by omega
        simp only [before,after,↓reduceDIte]

private theorem generateScalarInto_at {α : Type} (n base : ℕ) (build : Fin n → Comp α)
    (fuel cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+fuel=n)
    (i : ℕ) (hi : i<n) :
    (generateScalarInto n base build fuel cursor out hs hb).val[i]'(by rw [generateScalarInto_size];exact hi)=
      if before : i<cursor then out[i]'(by omega) else (build ⟨i,hi⟩).val :=by
  have equality:=congrArg (fun run : Comp (Array α)=>run.val[i]?)
    (generateScalarInto_eq_reference n base build fuel cursor out hs hb)
  rw [Array.getElem?_eq_getElem (by rw [generateScalarInto_size];exact hi),
    Array.getElem?_eq_getElem (by rw [generateScalarIntoReference_size];exact hi)] at equality
  exact (Option.some.inj equality).trans (generateScalarIntoReference_at n base build fuel cursor out hs hb i hi)

private theorem generateScalarIntoReference_cost {α : Type} (n base : ℕ) (build : Fin n → Comp α)
    (B : ℕ) (body : ∀i,(build i).cost≤B)
    (fuel cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+fuel=n) :
    (generateScalarIntoReference n base build fuel cursor out hs hb).cost≤(9+B)*fuel+2 :=by
  induction fuel generalizing cursor out with
  | zero=>simp [generateScalarIntoReference,Comp.cost]
  | succ fuel ih=>
    simp only [generateScalarIntoReference,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    have hc:=body ⟨cursor,by omega⟩
    have rest:=ih (cursor+1) (out.set cursor (build ⟨cursor,by omega⟩).val (by omega))
      (by simpa only [Array.size_set] using hs) (by omega)
    simp only [Nat.add_sub_cancel]
    simp only [Comp.cost] at hc rest
    rw [Nat.mul_succ]
    omega

private theorem generateScalarInto_cost {α : Type} (n base : ℕ) (build : Fin n → Comp α)
    (B : ℕ) (body : ∀i,(build i).cost≤B)
    (fuel cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+fuel=n) :
    (generateScalarInto n base build fuel cursor out hs hb).cost≤(9+B)*fuel+2 :=by
  rw [generateScalarInto_eq_reference]
  exact generateScalarIntoReference_cost n base build B body fuel cursor out hs hb

noncomputable def generateStoredScalars {α : Type} (kind : ScalarCell α) (fallback : α)
    (n : ℕ) (build : Fin n → Comp α) : Comp (Array α) :=by
  let frame:=reserveScalarCells kind fallback n
  let cursor:=Comp.emit .wordAdd (0:ℕ)
  let result:=generateScalarInto n 3 build n cursor.val frame.val.cells frame.val.size_eq (by change 0+n=n;omega)
  exact ⟨result.val,frame.trace++cursor.trace++result.trace⟩

@[simp] theorem generateStoredScalars_size {α : Type} (kind : ScalarCell α) (fallback : α)
    (n : ℕ) (build : Fin n → Comp α) :
    (generateStoredScalars kind fallback n build).val.size=n :=by
  unfold generateStoredScalars
  apply generateScalarInto_size

@[simp] theorem generateStoredScalars_at {α : Type} (kind : ScalarCell α) (fallback : α)
    (n : ℕ) (build : Fin n → Comp α) (i : Fin n) :
    (generateStoredScalars kind fallback n build).val[i.val]'(by rw [generateStoredScalars_size];exact i.isLt)=
      (build i).val :=by
  unfold generateStoredScalars
  rw [generateScalarInto_at (i:=i.val) (hi:=i.isLt)]
  simp only [Comp.emit_val,Nat.not_lt_zero,↓reduceDIte]

/-- Full initialized-prefix certificate for clients retaining the generated
column. This is derived from the executed indexed stores, not a declaration
that reserved fallback cells may be read. -/
theorem generateStoredScalars_initialized {α : Type} (kind : ScalarCell α) (fallback : α)
    (n : ℕ) (build : Fin n → Comp α) :
    InitializedScalarPrefix ((List.finRange n).map fun i=>(build i).val)
      (generateStoredScalars kind fallback n build).val n :=by
  refine ⟨?_,?_,?_⟩
  · simpa only [List.length_map,List.length_finRange] using generateStoredScalars_size kind fallback n build
  · simp
  · intro i hi
    have bound : i<n :=hi
    simpa using generateStoredScalars_at kind fallback n build ⟨i,bound⟩

/-- Every counter and object-relative destination address used by the loop is
bounded by n+3. Absolute addresses are supplied by the caller's arena span. -/
theorem generateScalarInto_counter_bound (n cursor fuel : ℕ) (budget : cursor+fuel=n) :
    cursor≤n ∧ fuel≤n ∧ cursor+3≤n+3 :=by omega

 theorem generateStoredScalars_cost {α : Type} (kind : ScalarCell α) (fallback : α)
    (n : ℕ) (build : Fin n → Comp α) (B : ℕ) (body : ∀i,(build i).cost≤B) :
    (generateStoredScalars kind fallback n build).cost≤(9+B)*n+7 :=by
  have run:=generateScalarInto_cost n 3 build B body n 0
    (reserveScalarCells kind fallback n).val.cells (reserveScalarCells kind fallback n).val.size_eq (by omega)
  unfold generateStoredScalars
  simp only [Comp.cost,List.length_append]
  change (reserveScalarCells kind fallback n).cost+1+(generateScalarInto n 3 build n 0 _ _ _).cost≤_
  rw [reserveScalarCells_cost]
  omega

/-- Initialize exactly an already allocated span. No second allocation or
reservation is performed. The span's actual payload and length descriptor registers are copied
once and drive all addresses and loop iterations. -/
noncomputable def generateScalarsInSpan {α : Type} {capacity : ℕ} (_kind : ScalarCell α)
    (span : ScalarSpan capacity) (n : ℕ) (lengthEq : span.length=n)
    (fallback : α) (build : Fin n → Comp α) : Comp (Array α) :=by
  let count:=Comp.emit .wordAdd (span.length+0)
  let base:=Comp.emit .wordAdd (span.payload+0)
  let cursor:=Comp.emit .wordAdd (0:ℕ)
  let result:=generateScalarInto n base.val build count.val cursor.val
    (Array.replicate span.length fallback)
    (by simp only [Array.size_replicate];exact lengthEq)
    (by change 0+span.length=n;omega)
  exact ⟨result.val,count.trace++base.trace++cursor.trace++result.trace⟩

@[simp] theorem generateScalarsInSpan_size {α : Type} {capacity : ℕ} (kind : ScalarCell α)
    (span : ScalarSpan capacity) (n : ℕ) (lengthEq : span.length=n)
    (fallback : α) (build : Fin n → Comp α) :
    (generateScalarsInSpan kind span n lengthEq fallback build).val.size=n :=by
  unfold generateScalarsInSpan
  apply generateScalarInto_size

@[simp] theorem generateScalarsInSpan_at {α : Type} {capacity : ℕ} (kind : ScalarCell α)
    (span : ScalarSpan capacity) (n : ℕ) (lengthEq : span.length=n)
    (fallback : α) (build : Fin n → Comp α) (i : Fin n) :
    (generateScalarsInSpan kind span n lengthEq fallback build).val[i.val]'(by rw [generateScalarsInSpan_size];exact i.isLt)=
      (build i).val :=by
  unfold generateScalarsInSpan
  rw [generateScalarInto_at (i:=i.val) (hi:=i.isLt)]
  simp only [Comp.emit_val,Nat.not_lt_zero,↓reduceDIte]

theorem generateScalarsInSpan_initialized {α : Type} {capacity : ℕ} (kind : ScalarCell α)
    (span : ScalarSpan capacity) (n : ℕ) (lengthEq : span.length=n)
    (fallback : α) (build : Fin n → Comp α) :
    InitializedScalarPrefix ((List.finRange n).map fun i=>(build i).val)
      (generateScalarsInSpan kind span n lengthEq fallback build).val n :=by
  refine ⟨?_,?_,?_⟩
  · simpa only [List.length_map,List.length_finRange] using generateScalarsInSpan_size kind span n lengthEq fallback build
  · simp
  · intro i hi
    simpa using generateScalarsInSpan_at kind span n lengthEq fallback build ⟨i,hi⟩

theorem generateScalarsInSpan_cost {α : Type} {capacity : ℕ} (kind : ScalarCell α)
    (span : ScalarSpan capacity) (n : ℕ) (lengthEq : span.length=n)
    (fallback : α) (build : Fin n → Comp α) (B : ℕ) (body : ∀i,(build i).cost≤B) :
    (generateScalarsInSpan kind span n lengthEq fallback build).cost≤(9+B)*n+5 :=by
  have run:=generateScalarInto_cost n span.payload build B body span.length 0
    (Array.replicate span.length fallback) (by simp only [Array.size_replicate];exact lengthEq) (by omega)
  unfold generateScalarsInSpan
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_singleton]
  change 1+1+1+(generateScalarInto n span.payload build span.length 0 _ _ _).cost≤_
  have product : (9+B)*span.length=(9+B)*n :=congrArg (fun size=>(9+B)*size) lengthEq
  omega

/-- Span generation without a default scalar. The nonempty path executes the
first callback once, writes its first cell, and starts the remaining loop at
cursor one. The empty path never attempts to fabricate a scalar of type α. -/
noncomputable def generateScalarsInSpanWithoutFallback {α : Type} {capacity : ℕ}
    (_kind : ScalarCell α) (span : ScalarSpan capacity) (n : ℕ)
    (lengthEq : span.length=n) (build : Fin n → Comp α) : Comp (Array α) :=
  Comp.bind (Comp.wordZeroGuard n) fun guard=>
  if stopped : guard.val=true then Comp.pure #[] else
    have positive : 0<n :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let first:=build ⟨0,positive⟩
    let base:=Comp.emit .wordAdd (span.payload+0)
    let address:=Comp.emit .wordAdd (base.val+0)
    let offset:=Comp.emit .wordSub (address.val-base.val)
    have zeroOffset : offset.val=0 :=by simp [offset,address,Comp.emit_val]
    let stored:=Comp.emit .arrayWrite ((Array.replicate n first.val).set offset.val first.val (by simp [zeroOffset];exact positive))
    let cursor:=Comp.emit .wordAdd (0+1)
    let remaining:=Comp.emit .wordSub (n-1)
    let rest:=generateScalarInto n base.val build remaining.val cursor.val stored.val
      (by simp [stored,Comp.emit_val]) (by change 1+(n-1)=n;omega)
    ⟨rest.val,[.call]++first.trace++base.trace++address.trace++offset.trace++stored.trace++
      cursor.trace++remaining.trace++[.call]++rest.trace⟩

@[simp] theorem generateScalarsInSpanWithoutFallback_size {α : Type} {capacity : ℕ}
    (kind : ScalarCell α) (span : ScalarSpan capacity) (n : ℕ)
    (lengthEq : span.length=n) (build : Fin n → Comp α) :
    (generateScalarsInSpanWithoutFallback kind span n lengthEq build).val.size=n :=by
  unfold generateScalarsInSpanWithoutFallback
  simp only [Comp.bind_val']
  split_ifs with stopped
  · have zero : n=0 :=by simpa using stopped
    simp [zero]
  · exact generateScalarInto_size _ _ _ _ _ _ _ _

@[simp] theorem generateScalarsInSpanWithoutFallback_at {α : Type} {capacity : ℕ}
    (kind : ScalarCell α) (span : ScalarSpan capacity) (n : ℕ)
    (lengthEq : span.length=n) (build : Fin n → Comp α) (i : Fin n) :
    (generateScalarsInSpanWithoutFallback kind span n lengthEq build).val[i.val]'
      (by rw [generateScalarsInSpanWithoutFallback_size];exact i.isLt)=(build i).val :=by
  unfold generateScalarsInSpanWithoutFallback
  simp only [Comp.bind_val']
  split_ifs with stopped
  · have zero : n=0 :=by simpa using stopped
    exact False.elim (by have:=i.isLt;omega)
  · rw [generateScalarInto_at (i:=i.val) (hi:=i.isLt)]
    by_cases zero : i.val=0
    · have same : i=⟨0,by omega⟩ :=Fin.ext zero
      simpa [zero,Comp.emit_val] using (congrArg (fun index=>(build index).val) same).symm
    · simp only [Comp.emit_val,show ¬i.val<0+1 by omega,↓reduceDIte]

@[simp] theorem generateScalarsInSpanWithoutFallback_toList {α : Type} {capacity : ℕ}
    (kind : ScalarCell α) (span : ScalarSpan capacity) (n : ℕ)
    (lengthEq : span.length=n) (build : Fin n → Comp α) :
    (generateScalarsInSpanWithoutFallback kind span n lengthEq build).val.toList=
      (List.finRange n).map fun i=>(build i).val :=by
  apply List.ext_getElem
  · simp [generateScalarsInSpanWithoutFallback_size]
  · intro i hi hj
    simpa using generateScalarsInSpanWithoutFallback_at kind span n lengthEq build ⟨i,by simpa using hj⟩

theorem generateScalarsInSpanWithoutFallback_initialized {α : Type} {capacity : ℕ}
    (kind : ScalarCell α) (span : ScalarSpan capacity) (n : ℕ)
    (lengthEq : span.length=n) (build : Fin n → Comp α) :
    InitializedScalarPrefix ((List.finRange n).map fun i=>(build i).val)
      (generateScalarsInSpanWithoutFallback kind span n lengthEq build).val n :=by
  refine ⟨?_,by simp,?_⟩
  · simpa using generateScalarsInSpanWithoutFallback_size kind span n lengthEq build
  · intro i hi
    simpa using generateScalarsInSpanWithoutFallback_at kind span n lengthEq build ⟨i,hi⟩

theorem generateScalarsInSpanWithoutFallback_cost {α : Type} {capacity : ℕ}
    (kind : ScalarCell α) (span : ScalarSpan capacity) (n : ℕ)
    (lengthEq : span.length=n) (build : Fin n → Comp α) (B : ℕ)
    (body : ∀i,(build i).cost≤B) :
    (generateScalarsInSpanWithoutFallback kind span n lengthEq build).cost≤(9+B)*n+4 :=by
  unfold generateScalarsInSpanWithoutFallback
  rw [Comp.bind_cost']
  simp only [Comp.wordZeroGuard_cost]
  split_ifs with stopped
  · simp only [Comp.pure_cost];omega
  · have positive : 0<n :=by
      by_contra nonpositive
      have zero : n=0 :=by omega
      exact stopped (by simp [zero])
    have first:=body ⟨0,positive⟩
    have rest:=generateScalarInto_cost n span.payload build B body (n-1) 1
      ((Array.replicate n (build ⟨0,positive⟩).val).set 0 (build ⟨0,positive⟩).val (by simp;exact positive))
      (by simp) (by omega)
    simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.emit] at *
    simp only [Nat.add_zero,Nat.zero_add,Nat.add_sub_cancel,Nat.sub_self] at *
    have product : (9+B)*n=(9+B)*(n-1)+(9+B) :=by
      conv_lhs=>rw [show n=(n-1)+1 by omega]
      ring
    omega

theorem generateScalarsInSpan_address_bound {capacity : ℕ} (span : ScalarSpan capacity)
    (n : ℕ) (lengthEq : span.length=n) (i : Fin n) : span.payload+i.val<capacity :=by
  have limit:=span.limit_eq
  have bounded:=span.limit_le
  omega

end SSSP.Primitives
