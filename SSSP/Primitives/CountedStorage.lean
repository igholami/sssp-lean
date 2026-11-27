import SSSP.Model.CostModel
import SSSP.Model.CertifiedBind
import SSSP.Primitives.ScalarArena
import Mathlib.Tactic

/-! Scalar storage in an object-relative reserved block.

A reservation advances the frame offset and writes its three word header fields
(base, size and capacity). `Array.replicate` below is the denotation of the
reserved, unread cells, NOT a physical fill operation. Its fallback cannot be
read by the copying loop: the source is a separate list and every destination
cell is overwritten in increasing address order. Only the complete array is
returned. Returned blocks remain live; constructor return does not authorize reuse.
`base=3` is an object-relative offset, not a shared physical base. Global
disjointness and release/reuse require threading the separate ScalarArena
ownership interface and its complete live-span inventory through callers.

Only scalar cell kinds are exported. Compound records must use separate scalar
columns (or handles to separately accounted objects). List head and tail below
are respectively one scalar and one link word. Every list test, dispatch, link
read, address calculation, cursor advance and recursive call is counted.
-/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

inductive ScalarCell : Type → Type
  | word : ScalarCell ℕ
  | real : ScalarCell ℝ
  | index (n : ℕ) : ScalarCell (Fin n)
  | bit : ScalarCell Bool

/-- Reservation header and logical view of the cells in one reusable frame.
The view does not authorize reads: permission is the initialized-prefix
predicate below, initially the empty prefix. -/
structure ScalarReservation (α : Type) (n : ℕ) where
  cells : Array α
  size_eq : cells.size=n
  base : ℕ
  base_eq : base=3
  extent : ℕ
  extent_eq : extent=n+3

/-- Cell `i` may be read only after the copying cursor has passed it. -/
def ScalarReadable {n : ℕ} (written : ℕ) (i : Fin n) : Prop :=i.val<written

theorem scalarReservation_unreadable {n : ℕ} (i : Fin n) : ¬ScalarReadable 0 i :=by
  exact Nat.not_lt_zero i.val

theorem scalarReservation_address_bound {α : Type} {n : ℕ}
    (frame : ScalarReservation α n) (i : Fin n) :
    frame.base+i.val<frame.extent :=by
  rw [frame.base_eq,frame.extent_eq]
  omega

theorem scalarFullPrefix_readable {n : ℕ} (i : Fin n) : ScalarReadable n i :=i.isLt

/-- A write extends the initialized prefix by precisely the current cell.
This is the storage-transition permission rule used by the copying loop. -/
theorem scalarWrite_prefix {n : ℕ} (cursor : ℕ) (hc : cursor<n) (i : Fin n) :
    ScalarReadable (cursor+1) i ↔ScalarReadable cursor i ∨i.val=cursor :=by
  unfold ScalarReadable
  omega

/-- Semantic initialization invariant for a scalar reservation. Only values
strictly below the cursor may be observed. It records actual stored values,
not merely a Boolean flag claiming that initialization happened. -/
structure InitializedScalarPrefix {α : Type} (expected : List α) (cells : Array α)
    (cursor : ℕ) : Prop where
  size_eq : cells.size=expected.length
  cursor_le : cursor≤expected.length
  agrees : ∀i (hi : i<cursor),cells[i]'(by omega)=expected[i]'(by omega)

theorem initializedScalarPrefix_empty {α : Type} (expected : List α) (cells : Array α)
    (hs : cells.size=expected.length) : InitializedScalarPrefix expected cells 0 :=
  ⟨hs,Nat.zero_le _,fun i hi=>False.elim (Nat.not_lt_zero i hi)⟩

/-- One real/word store initializes the next cell and preserves the already
readable prefix. This is the exact indexed-set transition used below. -/
theorem initializedScalarPrefix_write {α : Type} (expected : List α) (cells : Array α)
    (cursor : ℕ) (init : InitializedScalarPrefix expected cells cursor)
    (hc : cursor<expected.length) :
    InitializedScalarPrefix expected
      (cells.set cursor expected[cursor] (by rw [init.size_eq];exact hc)) (cursor+1) :=by
  refine ⟨by simpa only [Array.size_set] using init.size_eq,by omega,?_⟩
  intro i hi
  by_cases he : cursor=i
  · subst i
    simp only [Array.getElem_set,↓reduceIte]
  · have hib : i<cursor :=by omega
    simp only [Array.getElem_set,he,↓reduceIte]
    exact init.agrees i hib

/-- Reserve the cells without reading or filling them. Only the bounded
frame header is physically initialized here. -/
@[inline] def reserveScalarCells {α : Type} (_kind : ScalarCell α) (fallback : α) (n : ℕ) :
    Comp (ScalarReservation α n) :=by
  let extent:=Comp.emit .wordAdd (n+3)
  let storedBase:=Comp.emit .arrayWrite (0,3)
  let storedLength:=Comp.emit .arrayWrite (1,n)
  let storedExtent:=Comp.emit .arrayWrite (2,extent.val)
  exact {
    val := {
      cells := Array.replicate storedLength.val.2 fallback
      size_eq := by change (Array.replicate n fallback).size=n;exact Array.size_replicate
      base := storedBase.val.2
      base_eq := rfl
      extent := storedExtent.val.2
      extent_eq := rfl }
    trace := extent.trace++storedBase.trace++storedLength.trace++storedExtent.trace }

theorem reserveScalarCells_cost {α : Type} (kind : ScalarCell α) (fallback : α) (n : ℕ) :
    (reserveScalarCells kind fallback n).cost=4 :=rfl

/-- The header uses object-relative offsets. This equality gives no lifetime
or physical-region reuse permission. -/
theorem reserveScalarCells_relative_header {α : Type} (kind : ScalarCell α) (fallback : α) (n : ℕ) :
    (reserveScalarCells kind fallback n).val.base=3 ∧
    (reserveScalarCells kind fallback n).val.extent=n+3 :=⟨rfl,rfl⟩

private def scalarListLengthModel {α : Type} : List α → Comp ℕ
  | [] => {val:=0,trace:=[.arrayRead,.wordCmp,.branch]}
  | _::rest =>
      let tail:=scalarListLengthModel rest
      let next:=Comp.emit .wordAdd (tail.val+1)
      {val:=next.val,trace:=[.arrayRead,.wordCmp,.branch,.arrayRead,.call]++tail.trace++next.trace}

private theorem scalarListLengthModel_val {α : Type} (xs : List α) :
    (scalarListLengthModel xs).val=xs.length :=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [scalarListLengthModel,Comp.emit_val,List.length_cons,ih]

private theorem scalarListLengthModel_cost {α : Type} (xs : List α) :
    (scalarListLengthModel xs).cost=6*xs.length+3 :=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
      simp only [scalarListLengthModel,Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.emit] at ih ⊢
      omega

/-- Read a list handle, compare it with nil, and return the actual branch
result. Head/tail field loads belong to the selected nonempty block. -/
@[inline] def listNilGuard {α : Type} (xs : List α) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead xs) fun pointer=>
  Comp.bind (Comp.emit .wordCmp pointer.isEmpty) fun empty=>Comp.emit .branch empty

@[simp] theorem listNilGuard_val {α : Type} (xs : List α) : (listNilGuard xs).val=xs.isEmpty :=rfl

@[simp] theorem listNilGuard_cost {α : Type} (xs : List α) : (listNilGuard xs).cost=3 :=rfl

private def scalarListLength {α : Type} (xs : List α) : Comp ℕ :=by
  let guard:=listNilGuard xs
  let run : Comp ℕ :=if h : guard.val=true then Comp.pure 0 else by
      have hne : xs≠[] :=by
        intro he
        apply h
        change (listNilGuard xs).val=true
        rw [listNilGuard_val,he]
        rfl
      let link:=Comp.emit .arrayRead xs.tail
      let tail:=scalarListLength link.val
      let next:=Comp.emit .wordAdd (tail.val+1)
      exact {val:=next.val,trace:=link.trace++[.call]++tail.trace++next.trace}
  exact {val:=run.val,trace:=guard.trace++run.trace}
termination_by xs.length
decreasing_by
  simp_all only [Comp.emit_val]
  cases xs with
  | nil=>simp_all
  | cons x rest=>simp

private theorem scalarListLength_eq_model {α : Type} (xs : List α) :
    scalarListLength xs=scalarListLengthModel xs :=by
  induction xs with
  | nil=>rw [scalarListLength,scalarListLengthModel];rfl
  | cons x xs ih=>
      rw [scalarListLength,scalarListLengthModel]
      simp only [listNilGuard_val,List.isEmpty_cons,Bool.false_eq_true,↓reduceDIte,
        Comp.emit_val,List.tail_cons,ih]
      rfl

private theorem scalarListLength_val {α : Type} (xs : List α) :
    (scalarListLength xs).val=xs.length :=by
  rw [scalarListLength_eq_model]
  exact scalarListLengthModel_val xs

private theorem scalarListLength_cost {α : Type} (xs : List α) :
    (scalarListLength xs).cost=6*xs.length+3 :=by
  rw [scalarListLength_eq_model]
  exact scalarListLengthModel_cost xs

/-- Inline entry to the counted source-link length traversal. -/
@[inline] def countStoredList {α : Type} (xs : List α) : Comp ℕ :=scalarListLength xs

theorem countStoredList_val {α : Type} (xs : List α) : (countStoredList xs).val=xs.length :=
  scalarListLength_val xs

theorem countStoredList_cost {α : Type} (xs : List α) : (countStoredList xs).cost=6*xs.length+3 :=
  scalarListLength_cost xs

/-- Copy into the remaining, previously unread suffix of a fixed reservation.
The erased size/budget proofs ensure every destination index is in range.
No old destination cell is read. -/
private def copyScalarIntoModel {α : Type} (n : ℕ) :
    (xs : List α) → (cursor : ℕ) → (out : Array α) → out.size = n → cursor + xs.length = n → Comp (Array α)
  | [],_,out,_,_=>{val:=out,trace:=[.arrayRead,.wordCmp,.branch]}
  | x::xs,cursor,out,hsize,hbudget=>by
      let head:=Comp.emit .arrayRead x
      let link:=Comp.emit .arrayRead xs
      let address:=Comp.emit .wordAdd (cursor+3)
      let offset:=Comp.emit .wordSub (address.val-3)
      have hoffset : offset.val=cursor :=Nat.add_sub_cancel cursor 3
      have hi : offset.val<out.size :=by rw [hoffset,hsize];simp only [List.length_cons] at hbudget;omega
      let written:=Comp.emit .arrayWrite (address.val,out.set offset.val head.val hi)
      let next:=Comp.emit .wordAdd (cursor+1)
      let tail:=copyScalarIntoModel n link.val next.val written.val.2 (by change (out.set offset.val head.val hi).size=n;simpa only [Array.size_set] using hsize)
        (by change cursor+1+xs.length=n;simp only [List.length_cons] at hbudget;omega)
      exact {val:=tail.val,trace:=[.arrayRead,.wordCmp,.branch]++head.trace++link.trace++address.trace++offset.trace++
        written.trace++next.trace++[.call]++tail.trace}

private theorem copyScalarIntoModel_size {α : Type} (n : ℕ) (xs : List α) (cursor : ℕ)
    (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) :
    (copyScalarIntoModel n xs cursor out hsize hbudget).val.size=n :=by
  induction xs generalizing cursor out with
  | nil=>exact hsize
  | cons x xs ih=>
      simp only [copyScalarIntoModel,Comp.emit_val]
      apply ih

private theorem copyScalarIntoModel_at {α : Type} (n : ℕ) (xs : List α) (cursor : ℕ)
    (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) (i : ℕ) (hi : i<n) :
    (copyScalarIntoModel n xs cursor out hsize hbudget).val[i]'(by rw [copyScalarIntoModel_size];exact hi)=
      if h : i<cursor then out[i]'(by omega) else xs[i-cursor]'(by omega) :=by
  induction xs generalizing cursor out with
  | nil=>
      have hic : i<cursor :=by simp only [List.length_nil,Nat.add_zero] at hbudget;omega
      simp only [copyScalarIntoModel,hic,↓reduceDIte]
  | cons x xs ih=>
      simp only [copyScalarIntoModel,Comp.emit_val]
      rw [ih]
      simp only [Nat.add_sub_cancel]
      by_cases hbefore : i<cursor
      · have hnext : i<cursor+1 :=by omega
        simp only [hbefore,hnext,↓reduceDIte,Array.getElem_set]
        simp only [show ¬cursor=i by omega,↓reduceIte]
      · by_cases heq : i=cursor
        · subst i
          simp only [Nat.lt_succ_self,Nat.lt_irrefl,↓reduceDIte,Array.getElem_set,Nat.sub_self,
            List.getElem_cons_zero,↓reduceIte]
        · have hnext : ¬i<cursor+1 :=by omega
          have hsucc : i-cursor=(i-(cursor+1))+1 :=by omega
          simp only [hbefore,hnext,↓reduceDIte,hsucc,List.getElem_cons_succ]

private theorem copyScalarIntoModel_cost {α : Type} (n : ℕ) (xs : List α) (cursor : ℕ)
    (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) :
    (copyScalarIntoModel n xs cursor out hsize hbudget).cost=10*xs.length+3 :=by
  induction xs generalizing cursor out with
  | nil=>rfl
  | cons x xs ih=>
      simp only [copyScalarIntoModel,Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.emit]
      have ht:=ih (cursor+1) (out.set cursor x (by simp only [List.length_cons] at hbudget;omega))
        (by simpa only [Array.size_set] using hsize) (by simp only [List.length_cons] at hbudget;omega)
      change _ at ht
      simp only [Comp.cost,Nat.add_sub_cancel] at ht
      simp only [Nat.add_sub_cancel,List.length_cons]
      omega

private def copyScalarInto {α : Type} (n : ℕ) (xs : List α) (cursor : ℕ)
    (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) : Comp (Array α) :=by
  let guard:=listNilGuard xs
  let run : Comp (Array α) :=if h : guard.val=true then Comp.pure out else by
      have hne : xs≠[] :=by
        intro he
        apply h
        change (listNilGuard xs).val=true
        rw [listNilGuard_val,he]
        rfl
      have hpos : 0<xs.length :=List.length_pos_iff.mpr hne
      let head:=Comp.emit .arrayRead (xs.head hne)
      let link:=Comp.emit .arrayRead xs.tail
      let address:=Comp.emit .wordAdd (cursor+3)
      let offset:=Comp.emit .wordSub (address.val-3)
      have hoffset : offset.val=cursor :=Nat.add_sub_cancel cursor 3
      have hi : offset.val<out.size :=by rw [hoffset,hsize];omega
      let written:=Comp.emit .arrayWrite (address.val,out.set offset.val head.val hi)
      let next:=Comp.emit .wordAdd (cursor+1)
      let tail:=copyScalarInto n link.val next.val written.val.2
        (by change (out.set offset.val head.val hi).size=n;simpa only [Array.size_set] using hsize)
        (by
          change cursor+1+xs.tail.length=n
          cases xs with
          | nil=>contradiction
          | cons x rest=>simp only [List.tail_cons,List.length_cons] at hbudget ⊢;omega)
      exact {val:=tail.val,trace:=head.trace++link.trace++address.trace++offset.trace++written.trace++
        next.trace++[.call]++tail.trace}
  exact {val:=run.val,trace:=guard.trace++run.trace}
termination_by xs.length
decreasing_by
  simp_all only [Comp.emit_val]
  cases xs with
  | nil=>simp_all
  | cons x rest=>simp

private theorem copyScalarInto_eq_model {α : Type} (n : ℕ) (xs : List α) (cursor : ℕ)
    (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) :
    copyScalarInto n xs cursor out hsize hbudget=copyScalarIntoModel n xs cursor out hsize hbudget :=by
  induction xs generalizing cursor out with
  | nil=>rw [copyScalarInto,copyScalarIntoModel];rfl
  | cons x xs ih=>
      rw [copyScalarInto,copyScalarIntoModel]
      simp only [listNilGuard_val,List.isEmpty_cons,Bool.false_eq_true,↓reduceDIte,
        Comp.emit_val,List.head_cons,List.tail_cons,ih]
      rfl

private theorem copyScalarInto_size {α : Type} (n : ℕ) (xs : List α) (cursor : ℕ)
    (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) :
    (copyScalarInto n xs cursor out hsize hbudget).val.size=n :=by
  rw [copyScalarInto_eq_model]
  exact copyScalarIntoModel_size n xs cursor out hsize hbudget

private theorem copyScalarInto_at {α : Type} (n : ℕ) (xs : List α) (cursor : ℕ)
    (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) (i : ℕ) (hi : i<n) :
    (copyScalarInto n xs cursor out hsize hbudget).val[i]'(by rw [copyScalarInto_size];exact hi)=
      if h : i<cursor then out[i]'(by omega) else xs[i-cursor]'(by omega) :=by
  have h:=congrArg (fun run : Comp (Array α)=>run.val[i]?) (copyScalarInto_eq_model n xs cursor out hsize hbudget)
  rw [Array.getElem?_eq_getElem (by rw [copyScalarInto_size];exact hi),
    Array.getElem?_eq_getElem (by rw [copyScalarIntoModel_size];exact hi)] at h
  exact (Option.some.inj h).trans (copyScalarIntoModel_at n xs cursor out hsize hbudget i hi)

private theorem copyScalarInto_cost {α : Type} (n : ℕ) (xs : List α) (cursor : ℕ)
    (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) :
    (copyScalarInto n xs cursor out hsize hbudget).cost=10*xs.length+3 :=by
  rw [copyScalarInto_eq_model]
  exact copyScalarIntoModel_cost n xs cursor out hsize hbudget

/-- Reserve a fixed scalar block and copy every cell before exposing its array.
The cell-kind argument excludes compound objects from the one-cell contract. -/
def copyScalarList {α : Type} (kind : ScalarCell α) (fallback : α) (xs : List α) : Comp (Array α) :=by
  let count:=scalarListLength xs
  let reservation:=reserveScalarCells kind fallback count.val
  have hs : reservation.val.cells.size=xs.length :=by
    rw [reservation.val.size_eq,scalarListLength_val]
  let copied:=copyScalarInto xs.length xs 0 reservation.val.cells hs (by omega)
  exact {val:=copied.val,trace:=[.call]++count.trace++[.call]++reservation.trace++[.call]++copied.trace}

theorem copyScalarList_toList {α : Type} (kind : ScalarCell α) (fallback : α) (xs : List α) :
    (copyScalarList kind fallback xs).val.toList=xs :=by
  apply List.ext_getElem
  · simpa only [copyScalarList,Array.length_toList] using copyScalarInto_size xs.length xs 0 _ _ (by omega)
  · intro i hi hj
    let storage := (reserveScalarCells kind fallback (scalarListLength xs).val).val.cells
    have hs : storage.size=xs.length :=by
      rw [(reserveScalarCells kind fallback (scalarListLength xs).val).val.size_eq,scalarListLength_val]
    have h:=copyScalarInto_at xs.length xs 0 storage hs (by omega) i hj
    simpa only [copyScalarList,Array.getElem_toList,Nat.not_lt_zero,↓reduceDIte,Nat.sub_zero] using h

theorem copyScalarList_size {α : Type} (kind : ScalarCell α) (fallback : α) (xs : List α) :
    (copyScalarList kind fallback xs).val.size=xs.length :=by
  simpa only [Array.length_toList] using congrArg List.length (copyScalarList_toList kind fallback xs)

/-- Every publicly returned slot has passed the write cursor and contains
the copied source scalar. Reservation fallback values cannot be observed. -/
theorem copyScalarList_initialized {α : Type} (kind : ScalarCell α) (fallback : α) (xs : List α) :
    InitializedScalarPrefix xs (copyScalarList kind fallback xs).val xs.length :=by
  refine ⟨copyScalarList_size kind fallback xs,le_rfl,?_⟩
  intro i hi
  have hh := congrArg (fun entries : List α=>entries[i]?) (copyScalarList_toList kind fallback xs)
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem (by rw [copyScalarList_size];exact hi),
    List.getElem?_eq_getElem hi] at hh
  exact Option.some.inj hh

theorem copyScalarList_cost {α : Type} (kind : ScalarCell α) (fallback : α) (xs : List α) :
    (copyScalarList kind fallback xs).cost=16*xs.length+13 :=by
  unfold copyScalarList
  simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
  have hc:=scalarListLength_cost xs
  have hr:=reserveScalarCells_cost kind fallback (scalarListLength xs).val
  have ht:=copyScalarInto_cost xs.length xs 0
    (reserveScalarCells kind fallback (scalarListLength xs).val).val.cells
    (by rw [(reserveScalarCells kind fallback (scalarListLength xs).val).val.size_eq,scalarListLength_val]) (by omega)
  simp only [Comp.cost] at hc hr ht
  omega

/-- Empty scalar types need no fabricated fallback: the empty case reserves
only its header, while a nonempty source supplies an actual scalar register. -/
def copyScalarListWithoutFallback {α : Type} (kind : ScalarCell α) : List α→Comp (Array α)
  | []=>
      let extent:=Comp.emit .wordAdd (0+3)
      let base:=Comp.emit .arrayWrite 3
      let size:=Comp.emit .arrayWrite 0
      let capacity:=Comp.emit .arrayWrite extent.val
      {val:=#[],trace:=[.arrayRead,.wordCmp,.branch]++extent.trace++base.trace++size.trace++capacity.trace}
  | x::xs=>
      let copied:=copyScalarList kind x (x::xs)
      {val:=copied.val,trace:=[.arrayRead,.wordCmp,.branch,.call]++copied.trace}

theorem copyScalarListWithoutFallback_toList {α : Type} (kind : ScalarCell α) (xs : List α) :
    (copyScalarListWithoutFallback kind xs).val.toList=xs :=by
  cases xs with
  | nil=>rfl
  | cons x xs=>exact copyScalarList_toList kind x (x::xs)

theorem copyScalarListWithoutFallback_size {α : Type} (kind : ScalarCell α) (xs : List α) :
    (copyScalarListWithoutFallback kind xs).val.size=xs.length :=by
  simpa only [Array.length_toList] using congrArg List.length (copyScalarListWithoutFallback_toList kind xs)

theorem copyScalarListWithoutFallback_cost {α : Type} (kind : ScalarCell α) (xs : List α) :
    (copyScalarListWithoutFallback kind xs).cost≤16*xs.length+17 :=by
  cases xs with
  | nil=>change 7≤17;decide
  | cons x xs=>
      simp only [copyScalarListWithoutFallback,Comp.cost,List.length_append,List.length_cons,List.length_nil]
      have h:=copyScalarList_cost kind x (x::xs)
      simp only [Comp.cost,List.length_cons] at h
      omega

theorem copyScalarListWithoutFallback_initialized {α : Type} (kind : ScalarCell α) (xs : List α) :
    InitializedScalarPrefix xs (copyScalarListWithoutFallback kind xs).val xs.length :=by
  refine ⟨copyScalarListWithoutFallback_size kind xs,le_rfl,?_⟩
  intro i hi
  have hh:=congrArg (fun entries : List α=>entries[i]?) (copyScalarListWithoutFallback_toList kind xs)
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem (by rw [copyScalarListWithoutFallback_size];exact hi),
    List.getElem?_eq_getElem hi] at hh
  exact Option.some.inj hh

private def mapScalarIntoModel {α β : Type} (read : β→Comp α) (base : ℕ) (n : ℕ) :
    (xs : List β) → (cursor : ℕ) → (out : Array α) → out.size=n → cursor+xs.length=n → Comp (Array α)
  | [],_,out,_,_=>{val:=out,trace:=[.arrayRead,.wordCmp,.branch]}
  | x::xs,cursor,out,hsize,hbudget=>by
      let pointer:=Comp.emit .arrayRead x
      let head:=read pointer.val
      let link:=Comp.emit .arrayRead xs
      let address:=Comp.emit .wordAdd (base+cursor)
      let offset:=Comp.emit .wordSub (address.val-base)
      have hoffset : offset.val=cursor :=Nat.add_sub_cancel_left base cursor
      have hi : offset.val<out.size :=by rw [hoffset,hsize];simp only [List.length_cons] at hbudget;omega
      let written:=Comp.emit .arrayWrite (address.val,out.set offset.val head.val hi)
      let next:=Comp.emit .wordAdd (cursor+1)
      let tail:=mapScalarIntoModel read base n link.val next.val written.val.2
        (by change (out.set offset.val head.val hi).size=n;simpa only [Array.size_set] using hsize)
        (by change cursor+1+xs.length=n;simp only [List.length_cons] at hbudget;omega)
      exact {val:=tail.val,trace:=[.arrayRead,.wordCmp,.branch]++pointer.trace++[.call]++head.trace++link.trace++
        address.trace++offset.trace++written.trace++next.trace++[.call]++tail.trace}

private theorem mapScalarIntoModel_val {α β : Type} (read : β→Comp α) (base : ℕ) (n : ℕ) (xs : List β)
    (cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+xs.length=n) :
    (mapScalarIntoModel read base n xs cursor out hs hb).val=
    (copyScalarInto n (xs.map (fun x=>(read x).val)) cursor out hs (by simpa only [List.length_map] using hb)).val :=by
  rw [copyScalarInto_eq_model]
  induction xs generalizing cursor out with
  | nil=>rfl
  | cons x xs ih=>
      simp only [mapScalarIntoModel,copyScalarIntoModel,Comp.emit_val,List.map_cons,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
      exact ih _ _ _ _

private theorem mapScalarIntoModel_cost {α β : Type} (read : β→Comp α) (base : ℕ) (n : ℕ) (xs : List β)
    (cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+xs.length=n) :
    (mapScalarIntoModel read base n xs cursor out hs hb).cost=11*xs.length+(xs.map fun x=>(read x).cost).sum+3 :=by
  induction xs generalizing cursor out with
  | nil=>rfl
  | cons x xs ih=>
      simp only [mapScalarIntoModel,Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.emit]
      have ht:=ih (cursor+1) (out.set cursor (read x).val (by simp only [List.length_cons] at hb;omega))
        (by simpa only [Array.size_set] using hs) (by simp only [List.length_cons] at hb;omega)
      simp only [Comp.cost,Nat.add_sub_cancel_left,Nat.add_sub_cancel] at ht
      simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel,List.length_cons,List.map_cons,List.sum_cons]
      omega

private def mapScalarInto {α β : Type} (read : β→Comp α) (base : ℕ) (n : ℕ)
    (xs : List β) (cursor : ℕ) (out : Array α) (hsize : out.size=n) (hbudget : cursor+xs.length=n) :
    Comp (Array α) :=by
  let guard:=listNilGuard xs
  let run : Comp (Array α) :=if h : guard.val=true then Comp.pure out else by
      have hne : xs≠[] :=by
        intro he
        apply h
        change (listNilGuard xs).val=true
        rw [listNilGuard_val,he]
        rfl
      have hpos : 0<xs.length :=List.length_pos_iff.mpr hne
      let pointer:=Comp.emit .arrayRead (xs.head hne)
      let head:=read pointer.val
      let link:=Comp.emit .arrayRead xs.tail
      let address:=Comp.emit .wordAdd (base+cursor)
      let offset:=Comp.emit .wordSub (address.val-base)
      have hoffset : offset.val=cursor :=Nat.add_sub_cancel_left base cursor
      have hi : offset.val<out.size :=by rw [hoffset,hsize];omega
      let written:=Comp.emit .arrayWrite (address.val,out.set offset.val head.val hi)
      let next:=Comp.emit .wordAdd (cursor+1)
      let tail:=mapScalarInto read base n link.val next.val written.val.2
        (by change (out.set offset.val head.val hi).size=n;simpa only [Array.size_set] using hsize)
        (by
          change cursor+1+xs.tail.length=n
          cases xs with
          | nil=>contradiction
          | cons x rest=>simp only [List.tail_cons,List.length_cons] at hbudget ⊢;omega)
      exact {val:=tail.val,trace:=pointer.trace++[.call]++head.trace++link.trace++address.trace++offset.trace++
        written.trace++next.trace++[.call]++tail.trace}
  exact {val:=run.val,trace:=guard.trace++run.trace}
termination_by xs.length
decreasing_by
  simp_all only [Comp.emit_val]
  cases xs with
  | nil=>simp_all
  | cons x rest=>simp

private theorem mapScalarInto_eq_model {α β : Type} (read : β→Comp α) (base n : ℕ)
    (xs : List β) (cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+xs.length=n) :
    mapScalarInto read base n xs cursor out hs hb=mapScalarIntoModel read base n xs cursor out hs hb :=by
  induction xs generalizing cursor out with
  | nil=>rw [mapScalarInto,mapScalarIntoModel];rfl
  | cons x xs ih=>
      rw [mapScalarInto,mapScalarIntoModel]
      simp only [listNilGuard_val,List.isEmpty_cons,Bool.false_eq_true,↓reduceDIte,
        Comp.emit_val,List.head_cons,List.tail_cons,ih]
      rfl

private theorem mapScalarInto_val {α β : Type} (read : β→Comp α) (base n : ℕ)
    (xs : List β) (cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+xs.length=n) :
    (mapScalarInto read base n xs cursor out hs hb).val=
      (copyScalarInto n (xs.map (fun x=>(read x).val)) cursor out hs (by simpa only [List.length_map] using hb)).val :=by
  rw [mapScalarInto_eq_model]
  exact mapScalarIntoModel_val read base n xs cursor out hs hb

private theorem mapScalarInto_cost {α β : Type} (read : β→Comp α) (base n : ℕ)
    (xs : List β) (cursor : ℕ) (out : Array α) (hs : out.size=n) (hb : cursor+xs.length=n) :
    (mapScalarInto read base n xs cursor out hs hb).cost=11*xs.length+(xs.map fun x=>(read x).cost).sum+3 :=by
  rw [mapScalarInto_eq_model]
  exact mapScalarIntoModel_cost read base n xs cursor out hs hb

/-- Project a scalar column from existing object handles directly into fixed
storage. The callback performs its own field reads; its actual trace is retained
and summed. No native List.map is executed to construct a projection input.
`β` list heads are handles to objects whose bodies must be separately charged.
No generic compound-object one-cell copy is claimed. -/
def mapScalarList {α β : Type} (kind : ScalarCell α) (read : β→Comp α) : List β→Comp (Array α)
  | []=>{val:=#[],trace:=[.arrayRead,.wordCmp,.branch,.wordAdd,.arrayWrite,.arrayWrite,.arrayWrite]}
  | x::xs=>by
      let count:=countStoredList (x::xs)
      let pointer:=Comp.emit .arrayRead x
      let first:=read pointer.val
      let reservation:=reserveScalarCells kind first.val count.val
      have hs : reservation.val.cells.size=(x::xs).length :=by
        rw [reservation.val.size_eq,countStoredList_val]
      let copied:=mapScalarInto read 3 (x::xs).length (x::xs) 0 reservation.val.cells hs (by omega)
      exact {val:=copied.val,trace:=[.arrayRead,.wordCmp,.branch,.call]++count.trace++pointer.trace++[.call]++
        first.trace++[.call]++reservation.trace++[.call]++copied.trace}

theorem mapScalarList_toList {α β : Type} (kind : ScalarCell α) (read : β→Comp α) (xs : List β) :
    (mapScalarList kind read xs).val.toList=xs.map (fun x=>(read x).val) :=by
  cases xs with
  | nil=>rfl
  | cons x xs=>
      let items:=x::xs
      let storage:=(reserveScalarCells kind (read x).val (countStoredList items).val).val.cells
      have hs : storage.size=items.length :=by
        rw [(reserveScalarCells kind (read x).val (countStoredList items).val).val.size_eq,countStoredList_val]
      change (mapScalarInto read 3 items.length items 0 storage hs (by omega)).val.toList=items.map (fun x=>(read x).val)
      rw [mapScalarInto_val]
      apply List.ext_getElem
      · simpa only [Array.length_toList,List.length_map] using
          copyScalarInto_size items.length (items.map (fun x=>(read x).val)) 0 storage hs (by simp)
      · intro i hi hj
        have h:=copyScalarInto_at items.length (items.map (fun x=>(read x).val)) 0 storage hs
          (by simp) i (by simpa only [List.length_map] using hj)
        simpa only [Array.getElem_toList,Nat.not_lt_zero,↓reduceDIte,Nat.sub_zero] using h

theorem mapScalarList_size {α β : Type} (kind : ScalarCell α) (read : β→Comp α) (xs : List β) :
    (mapScalarList kind read xs).val.size=xs.length :=by
  simpa only [Array.length_toList,List.length_map] using congrArg List.length (mapScalarList_toList kind read xs)

theorem mapScalarList_cost {α β : Type} (kind : ScalarCell α) (read : β→Comp α) (xs : List β) :
    (mapScalarList kind read xs).cost≤17*xs.length+2*(xs.map fun x=>(read x).cost).sum+18 :=by
  cases xs with
  | nil=>change 7≤18;decide
  | cons x xs=>
      unfold mapScalarList
      simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
      have hc:=countStoredList_cost (x::xs)
      have hr:=reserveScalarCells_cost kind (read x).val (countStoredList (x::xs)).val
      have ht:=mapScalarInto_cost read 3 (x::xs).length (x::xs) 0
        (reserveScalarCells kind (read x).val (countStoredList (x::xs)).val).val.cells
        (by rw [(reserveScalarCells kind (read x).val (countStoredList (x::xs)).val).val.size_eq,countStoredList_val]) (by omega)
      simp only [Comp.cost,List.length_cons,List.map_cons,List.sum_cons] at hc hr ht ⊢
      change _ at hc hr ht
      simp only [Comp.emit,List.length_cons,List.length_nil]
      omega

/-- Project a scalar column into an already allocated ambient-arena span.
No reservation or header is repeated. Every store uses the actual span payload.
The source-length certificate is structural; the caller computes/retains the
length before allocating the span. -/
def mapScalarsInSpan {α β : Type} (_kind : ScalarCell α) {capacity : ℕ}
    (span : ScalarSpan capacity) (n : ℕ) (_length : span.length=n) (read : β→Comp α) :
    (xs : List β) → xs.length=n → Comp (Array α)
  | [],_=>{val:=#[],trace:=[.arrayRead,.wordCmp,.branch]}
  | x::xs,hxs=>by
      let pointer:=Comp.emit .arrayRead x
      let first:=read pointer.val
      let base:=Comp.emit .wordAdd (span.payload+0)
      let unread:=Array.replicate n first.val
      let copied:=mapScalarInto read base.val n (x::xs) 0 unread (by change (Array.replicate n first.val).size=n;exact Array.size_replicate)
        (by simpa only [Nat.zero_add] using hxs)
      exact {val:=copied.val,trace:=[.arrayRead,.wordCmp,.branch]++pointer.trace++[.call]++first.trace++
        base.trace++[.call]++copied.trace}

theorem mapScalarsInSpan_toList {α β : Type} (kind : ScalarCell α) {capacity : ℕ}
    (span : ScalarSpan capacity) (n : ℕ) (length : span.length=n) (read : β→Comp α)
    (xs : List β) (hxs : xs.length=n) :
    (mapScalarsInSpan kind span n length read xs hxs).val.toList=xs.map (fun x=>(read x).val) :=by
  cases xs with
  | nil=>rfl
  | cons x xs=>
      let items:=x::xs
      have hitems : items.length=n :=hxs
      let unread:=Array.replicate n (read x).val
      have hs : unread.size=n :=Array.size_replicate
      change (mapScalarInto read span.payload n items 0 unread hs (by simpa only [Nat.zero_add] using hitems)).val.toList=items.map _
      rw [mapScalarInto_val]
      apply List.ext_getElem
      · have h:=copyScalarInto_size n (items.map (fun x=>(read x).val)) 0 unread hs
          (by simpa only [List.length_map,Nat.zero_add] using hitems)
        simpa only [Array.length_toList,List.length_map] using h.trans hitems.symm
      · intro i hi hj
        have h:=copyScalarInto_at n (items.map (fun x=>(read x).val)) 0 unread hs
          (by simpa only [List.length_map,Nat.zero_add] using hitems) i (by simpa only [List.length_map,hitems] using hj)
        simpa only [Array.getElem_toList,Nat.not_lt_zero,↓reduceDIte,Nat.sub_zero] using h

theorem mapScalarsInSpan_size {α β : Type} (kind : ScalarCell α) {capacity : ℕ}
    (span : ScalarSpan capacity) (n : ℕ) (length : span.length=n) (read : β→Comp α)
    (xs : List β) (hxs : xs.length=n) :
    (mapScalarsInSpan kind span n length read xs hxs).val.size=n :=by
  have h:=congrArg List.length (mapScalarsInSpan_toList kind span n length read xs hxs)
  simpa only [Array.length_toList,List.length_map,hxs] using h

theorem mapScalarsInSpan_initialized {α β : Type} (kind : ScalarCell α) {capacity : ℕ}
    (span : ScalarSpan capacity) (n : ℕ) (length : span.length=n) (read : β→Comp α)
    (xs : List β) (hxs : xs.length=n) :
    InitializedScalarPrefix (xs.map (fun x=>(read x).val))
      (mapScalarsInSpan kind span n length read xs hxs).val n :=by
  refine ⟨by rw [mapScalarsInSpan_size,List.length_map,hxs],by simpa only [List.length_map,hxs] using (le_rfl : n≤n),?_⟩
  intro i hi
  have hh:=congrArg (fun entries : List α=>entries[i]?) (mapScalarsInSpan_toList kind span n length read xs hxs)
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem (by rw [mapScalarsInSpan_size];exact hi),
    List.getElem?_eq_getElem (by simpa only [List.length_map,hxs] using hi)] at hh
  exact Option.some.inj hh

theorem mapScalarsInSpan_cost {α β : Type} (kind : ScalarCell α) {capacity : ℕ}
    (span : ScalarSpan capacity) (n : ℕ) (length : span.length=n) (read : β→Comp α)
    (xs : List β) (hxs : xs.length=n) :
    (mapScalarsInSpan kind span n length read xs hxs).cost≤11*n+2*(xs.map fun x=>(read x).cost).sum+10 :=by
  cases xs with
  | nil=>change 3≤_;omega
  | cons x xs=>
      have ht:=mapScalarInto_cost read span.payload n (x::xs) 0 (Array.replicate n (read x).val)
        Array.size_replicate (by simpa only [Nat.zero_add] using hxs)
      unfold mapScalarsInSpan
      simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.emit]
      simp only [Comp.cost,List.length_cons,List.map_cons,List.sum_cons,Nat.add_zero] at ht hxs ⊢
      omega

theorem mapScalarsInSpan_address_bound {capacity : ℕ} (span : ScalarSpan capacity)
    (n : ℕ) (length : span.length=n) (i : Fin n) : span.payload+i.val<span.limit :=by
  rw [span.limit_eq,length]
  omega

end SSSP.Primitives
