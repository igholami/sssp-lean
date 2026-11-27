import SSSP.Primitives.CountedInitializableArrayContract

/-!
# Known initializable word arrays with uniform primitive-operation bounds

Katoh--Goto, In-Place Initializable Arrays, arXiv:1709.08900v5, Section2:
https://arxiv.org/abs/1709.08900

The folklore chain implementation uses three word arrays, counter updates,
indexed reads/writes and comparisons. The external result supplies one
positive absolute overhead for all lengths and identifier ranges. Complete
backend traces include calls and contain only word/array/control operations.
Read, write and initialization are constant worst-case operations; none is
assumed to contain exactly one primitive instruction.

The one-operation interface below is retained only for existing normalized
mathematical analysis. Actual instrumented code must use the counted backend
and preserve its full trace.
-/
set_option autoImplicit false

namespace SSSP.External
axiom initializableArrayRouting_exists : Nonempty SSSP.Primitives.CountedInitializableArrayFamily
end SSSP.External

namespace SSSP.Primitives
open SSSP.Model

noncomputable def initializableArrayFamily : CountedInitializableArrayFamily :=
  Classical.choice SSSP.External.initializableArrayRouting_exists

noncomputable def initializableArrayOverhead : ℕ :=initializableArrayFamily.overhead

theorem initializableArrayOverhead_pos : 0 < initializableArrayOverhead :=initializableArrayFamily.positive

noncomputable def countedInitializableArrayRouting (n m : ℕ) :
    CountedInitializableArrayRouting initializableArrayOverhead n m :=initializableArrayFamily.routing n m

/-- Normalized analysis interface; use the counted backend for actual traces. -/
noncomputable def initializableArrayRouting (n m : ℕ) : InitializableArrayRouting n m :=
  (countedInitializableArrayRouting n m).reference

structure KnownInitializableArray (n m : ℕ) where
  state : (initializableArrayRouting n m).State

namespace KnownInitializableArray
variable {n m : ℕ}
noncomputable def get (array : KnownInitializableArray n m) (i : Fin n) : Option (Fin m) :=
  ((initializableArrayRouting n m).read array.state i).val
noncomputable instance : CoeFun (KnownInitializableArray n m) (fun _ =>Fin n → Option (Fin m)) :=⟨get⟩
noncomputable def read (array : KnownInitializableArray n m) (i : Fin n) : Comp (Option (Fin m)) :=
  (initializableArrayRouting n m).read array.state i
noncomputable def write (array : KnownInitializableArray n m) (i : Fin n) (value : Option (Fin m)) :
    Comp (KnownInitializableArray n m) :=
  Comp.map (fun state =>⟨state⟩) ((initializableArrayRouting n m).write array.state i value)
noncomputable def set (array : KnownInitializableArray n m) (i : Fin n) (value : Option (Fin m)) :
    KnownInitializableArray n m := (array.write i value).val
noncomputable def create : Comp (KnownInitializableArray n m) :=
  Comp.map (fun state =>⟨state⟩) (initializableArrayRouting n m).create
noncomputable def empty : KnownInitializableArray n m := create.val

@[simp] theorem read_val (array : KnownInitializableArray n m) (i : Fin n) : (array.read i).val=array i :=rfl
@[simp] theorem write_val (array : KnownInitializableArray n m) (i : Fin n) (value : Option (Fin m)) :
    (array.write i value).val=array.set i value :=rfl
@[simp] theorem get_empty (i : Fin n) : (empty : KnownInitializableArray n m) i=none :=
  (initializableArrayRouting n m).create_read i
@[simp] theorem get_set (array : KnownInitializableArray n m) (i : Fin n) (value : Option (Fin m)) (j : Fin n) :
    (array.set i value) j=Function.update (fun v =>array v) i value j := by
  change ((initializableArrayRouting n m).read
    ((initializableArrayRouting n m).write array.state i value).val j).val=_
  rw [(initializableArrayRouting n m).write_read]
  by_cases he : j=i <;> simp [he,Function.update_of_ne,get]
@[simp] theorem read_cost (array : KnownInitializableArray n m) (i : Fin n) : (array.read i).cost=1 := by
  change ((initializableArrayRouting n m).read array.state i).trace.length=1
  rw [(initializableArrayRouting n m).read_trace]
  rfl
@[simp] theorem write_cost (array : KnownInitializableArray n m) (i : Fin n) (value : Option (Fin m)) :
    (array.write i value).cost=1 := by
  change ((initializableArrayRouting n m).write array.state i value).trace.length=1
  rw [(initializableArrayRouting n m).write_trace]
  rfl
@[simp] theorem create_cost : (create : Comp (KnownInitializableArray n m)).cost=1 := by
  change (initializableArrayRouting n m).create.trace.length=1
  rw [(initializableArrayRouting n m).create_trace]
  rfl
end KnownInitializableArray
end SSSP.Primitives
