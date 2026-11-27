import SSSP.External.InitializableArrayRouting
import SSSP.Model.ControlPrimitives

/-! Actual known-array execution. Dimensions are retained input words; casts
only transport erased bounds. All backend traces survive unchanged. The
normalized array interface is used only in denotation lemmas, never here. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure CountedInitializableArray (n m : ℕ) where
  lengthWord : ℕ
  length_eq : lengthWord=n
  rangeWord : ℕ
  range_eq : rangeWord=m
  state : (countedInitializableArrayRouting lengthWord rangeWord).State

namespace CountedInitializableArray
variable {n m : ℕ}

@[inline] noncomputable def read (array : CountedInitializableArray n m) (i : Fin n) :
    Comp (Option (Fin m)) :=
  let run:=(countedInitializableArrayRouting array.lengthWord array.rangeWord).read
    array.state (Fin.cast array.length_eq.symm i)
  ⟨cast (congrArg (fun k=>Option (Fin k)) array.range_eq) run.val,run.trace⟩

@[inline] noncomputable def write (array : CountedInitializableArray n m)
    (i : Fin n) (value : Option (Fin m)) : Comp (CountedInitializableArray n m) :=
  let run:=(countedInitializableArrayRouting array.lengthWord array.rangeWord).write
    array.state (Fin.cast array.length_eq.symm i)
    (cast (congrArg (fun k=>Option (Fin k)) array.range_eq.symm) value)
  ⟨{array with state:=run.val},run.trace⟩

noncomputable def create (length range : ℕ) (length_eq : length=n) (range_eq : range=m) :
    Comp (CountedInitializableArray n m) :=by
  let copiedLength:=Comp.wordAdd length 0
  let copiedRange:=Comp.wordAdd range 0
  let run:=(countedInitializableArrayRouting copiedLength.val copiedRange.val).create
  exact ⟨⟨copiedLength.val,by simpa only [copiedLength,Comp.wordAdd_val,Nat.add_zero] using length_eq,
    copiedRange.val,by simpa only [copiedRange,Comp.wordAdd_val,Nat.add_zero] using range_eq,run.val⟩,
    copiedLength.trace++copiedRange.trace++run.trace⟩

theorem read_cost (array : CountedInitializableArray n m) (i : Fin n) :
    (array.read i).cost≤ initializableArrayOverhead :=
  (countedInitializableArrayRouting array.lengthWord array.rangeWord).read_cost _ _

theorem write_cost (array : CountedInitializableArray n m)
    (i : Fin n) (value : Option (Fin m)) :
    (array.write i value).cost≤ initializableArrayOverhead :=
  (countedInitializableArrayRouting array.lengthWord array.rangeWord).write_cost _ _ _

theorem create_cost (length range : ℕ) (length_eq : length=n) (range_eq : range=m) :
    (create length range length_eq range_eq).cost≤ initializableArrayOverhead+2 :=by
  have bound:=(countedInitializableArrayRouting (length+0) (range+0)).create_cost
  simpa only [create,Comp.cost,List.length_append,Comp.wordAdd,Comp.emit,
    List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add,Nat.add_comm] using Nat.add_le_add_left bound 2

/-- Erased observation for correctness proofs, not an algorithmic lookup. -/
noncomputable def denotes (array : CountedInitializableArray n m) : Fin n→Option (Fin m) :=
  fun i=>(array.read i).val

@[simp] theorem create_denotes (length range : ℕ) (length_eq : length=n)
    (range_eq : range=m) (i : Fin n) :
    (create length range length_eq range_eq).val.denotes i=none :=by
  subst n;subst m
  simp only [denotes,read,create,Comp.wordAdd_val,Nat.add_zero]
  exact (countedInitializableArrayRouting length range).create_read i

@[simp] theorem write_denotes (array : CountedInitializableArray n m)
    (i j : Fin n) (value : Option (Fin m)) :
    (array.write i value).val.denotes j=if j=i then value else array.denotes j :=by
  rcases array with ⟨length,length_eq,range,range_eq,state⟩
  subst n;subst m
  simp only [denotes,read,write]
  exact (countedInitializableArrayRouting length range).write_read state i value j
end CountedInitializableArray
end SSSP.Primitives
