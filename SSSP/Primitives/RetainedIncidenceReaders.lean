import SSSP.Primitives.ReadonlyGraphInput
import SSSP.Model.ControlPrimitives
import Mathlib.Tactic

/-! Two incidence IDs per original edge. Runtime decoding uses one shift,
one doubling word-add, and a charged equality/branch. Endpoint readers then
consume the actual supplied graph columns. Specifications use division only
in erased value laws. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

/-- Erased edge-ID denotation of an incidence. -/
def incidenceEdgeSpec {G : Multigraph} {count : ℕ} (same : count=2*G.m) (handle : Fin count) : Fin G.m :=
  ⟨handle.val/2,by have inside:=handle.isLt;omega⟩

/-- Erased orientation denotation: even handles name the source endpoint. -/
def incidenceForwardSpec (handle : ℕ) : Bool :=decide (handle=handle/2+handle/2)

@[inline] def decodeRetainedIncidence {G : Multigraph} {count : ℕ}
    (same : count=2*G.m) (handle : Fin count) : Comp (Fin G.m×Bool) :=by
  let edge:=Comp.wordShiftRight handle.val 1
  have edgeEq : edge.val=handle.val/2 :=by simp only [edge,Comp.wordShiftRight,Comp.emit_val,Nat.shiftRight_eq_div_pow]
  have inside : edge.val<G.m :=by
    rw [edgeEq]
    have bound:=handle.isLt
    omega
  let doubled:=Comp.wordAdd edge.val edge.val
  let tested:=Comp.wordEq handle.val doubled.val
  let selected:=Comp.branchValue tested.val
  exact ⟨(⟨edge.val,inside⟩,selected.val),edge.trace++doubled.trace++tested.trace++selected.trace⟩

@[simp] theorem decodeRetainedIncidence_cost {G : Multigraph} {count : ℕ}
    (same : count=2*G.m) (handle : Fin count) : (decodeRetainedIncidence same handle).cost=4 :=rfl

@[simp] theorem decodeRetainedIncidence_val {G : Multigraph} {count : ℕ}
    (same : count=2*G.m) (handle : Fin count) :
    (decodeRetainedIncidence same handle).val=(incidenceEdgeSpec same handle,incidenceForwardSpec handle.val) :=by
  simp only [decodeRetainedIncidence,incidenceEdgeSpec,incidenceForwardSpec,Comp.wordShiftRight,
    Comp.emit_val,Nat.shiftRight_eq_div_pow,Comp.wordAdd_val,Comp.wordEq_val,Comp.branchValue_val]

@[inline] def readRetainedIncidenceSource {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) : Comp (Fin G.n) :=
  Comp.bind (decodeRetainedIncidence same handle) fun decoded=>
    if decoded.2 then input.readSource decoded.1 else input.readTarget decoded.1

@[inline] def readRetainedIncidenceTarget {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) : Comp (Fin G.n) :=
  Comp.bind (decodeRetainedIncidence same handle) fun decoded=>
    if decoded.2 then input.readTarget decoded.1 else input.readSource decoded.1

@[simp] theorem readRetainedIncidenceSource_cost {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) : (readRetainedIncidenceSource input same handle).cost=8 :=by
  simp only [readRetainedIncidenceSource,Comp.bind_cost',decodeRetainedIncidence_cost]
  split_ifs <;> simp only [ReadonlyGraphInput.readSource_cost,ReadonlyGraphInput.readTarget_cost]

@[simp] theorem readRetainedIncidenceTarget_cost {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) : (readRetainedIncidenceTarget input same handle).cost=8 :=by
  simp only [readRetainedIncidenceTarget,Comp.bind_cost',decodeRetainedIncidence_cost]
  split_ifs <;> simp only [ReadonlyGraphInput.readSource_cost,ReadonlyGraphInput.readTarget_cost]

@[simp] theorem readRetainedIncidenceSource_val {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) :
    (readRetainedIncidenceSource input same handle).val=
      if incidenceForwardSpec handle.val then G.u (incidenceEdgeSpec same handle) else G.v (incidenceEdgeSpec same handle) :=by
  simp only [readRetainedIncidenceSource,Comp.bind_val',decodeRetainedIncidence_val]
  split_ifs <;> simp only [ReadonlyGraphInput.readSource_val,ReadonlyGraphInput.readTarget_val]

@[simp] theorem readRetainedIncidenceTarget_val {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) :
    (readRetainedIncidenceTarget input same handle).val=
      if incidenceForwardSpec handle.val then G.v (incidenceEdgeSpec same handle) else G.u (incidenceEdgeSpec same handle) :=by
  simp only [readRetainedIncidenceTarget,Comp.bind_val',decodeRetainedIncidence_val]
  split_ifs <;> simp only [ReadonlyGraphInput.readSource_val,ReadonlyGraphInput.readTarget_val]
end SSSP.Primitives
