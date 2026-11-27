import SSSP.Primitives.InitializableArrayReference

/-! Uniform word-operation bounds for the known initializable-array algorithm.
The folklore three-array implementation (Katoh--Goto, Section 2) uses only
indexed word loads/stores, comparisons, branches and counter updates. Its
constant is uniform in both dimensions; one abstract array operation need not
be one primitive instruction. Reference observations below are analysis only. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def WordRoutingOp : Op→Prop
  | .wordAdd | .wordSub | .wordCmp | .wordShift | .wordBit
  | .arrayRead | .arrayWrite | .branch | .call=>True
  | _=>False

structure CountedInitializableArrayRouting (scale n m : ℕ) where
  State : Type
  read : State→Fin n→Comp (Option (Fin m))
  write : State→Fin n→Option (Fin m)→Comp State
  create : Comp State
  read_cost : ∀s i,(read s i).cost≤scale
  write_cost : ∀s i value,(write s i value).cost≤scale
  create_cost : create.cost≤scale
  read_call : ∀s i,(read s i).trace.head?=some Op.call
  write_call : ∀s i value,(write s i value).trace.head?=some Op.call
  create_call : create.trace.head?=some Op.call
  read_words : ∀s i,∀op∈(read s i).trace,WordRoutingOp op
  write_words : ∀s i value,∀op∈(write s i value).trace,WordRoutingOp op
  create_words : ∀op∈create.trace,WordRoutingOp op
  create_read : ∀i,(read create.val i).val=none
  write_read : ∀s i value j,(read (write s i value).val j).val=
    if j=i then value else (read s j).val

/-- The overhead is chosen once for every array length and identifier range. -/
structure CountedInitializableArrayFamily where
  overhead : ℕ
  positive : 0<overhead
  routing : ∀n m,CountedInitializableArrayRouting overhead n m

namespace CountedInitializableArrayRouting
variable {scale n m : ℕ}

/-- Mathematical one-unit observation used only by normalized reference
analysis. Actual instrumented executions retain `backend`'s complete traces. -/
def reference (backend : CountedInitializableArrayRouting scale n m) : InitializableArrayRouting n m := {
  State:=backend.State
  read:=fun state index=>⟨(backend.read state index).val,[Op.arrayRead]⟩
  write:=fun state index value=>⟨(backend.write state index value).val,[Op.arrayWrite]⟩
  create:=⟨backend.create.val,[Op.arrayWrite]⟩
  read_trace:=by intros;rfl
  write_trace:=by intros;rfl
  create_trace:=rfl
  create_read:=backend.create_read
  write_read:=backend.write_read }

theorem actual_read_cost_le (backend : CountedInitializableArrayRouting scale n m)
    (state : backend.State) (index : Fin n) :
    (backend.read state index).cost≤scale*(backend.reference.read state index).cost :=by
  simpa only [reference,Comp.cost,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] using backend.read_cost state index

theorem actual_write_cost_le (backend : CountedInitializableArrayRouting scale n m)
    (state : backend.State) (index : Fin n) (value : Option (Fin m)) :
    (backend.write state index value).cost≤scale*(backend.reference.write state index value).cost :=by
  simpa only [reference,Comp.cost,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] using backend.write_cost state index value
end CountedInitializableArrayRouting
end SSSP.Primitives
