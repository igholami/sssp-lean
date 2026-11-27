import SSSP.Primitives.MST
import SSSP.Primitives.ReadonlyGraphInput
import SSSP.Primitives.RetainedScalarGeneration
import SSSP.Primitives.RetainedScalarTransport

/-! Physical quotient input for the MST growth passes. The quotient and its
original-edge map are proof-only denotations; execution reads returned scalar
columns. The initial quotient aliases the supplied graph columns and actually
writes the original-edge identifiers, rather than storing an identity closure. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedMSTQuotient {capacity : ℕ} {G : Multigraph} (Q : QuotientGraph G)
    (live : List (ScalarSpan capacity)) where
  graph : ReadonlyGraphInput capacity Q.H live
  origin : RetainedScalarArray capacity (Fin G.m) Q.H.m
  origin_owned : ScalarArrayOwnership live origin
  origin_spec : ∀e : Fin Q.H.m,origin.cells[e.val]'(by rw [origin.size_eq];exact e.isLt)=Q.origEdge e

namespace RetainedMSTQuotient
variable {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)}

@[inline] def readOrigin (input : RetainedMSTQuotient Q live) (e : Fin Q.H.m) : Comp (Fin G.m) :=
  readRetainedScalar input.origin input.origin_owned e

@[inline] def readKey (input : RetainedMSTQuotient Q live) (e : Fin Q.H.m) : Comp EdgeKey :=
  let weight:=input.graph.readWeight e
  let origin:=input.readOrigin e
  ⟨⟨weight.val,origin.val.val⟩,weight.trace++origin.trace⟩

@[simp] theorem readOrigin_cost (input : RetainedMSTQuotient Q live) (e : Fin Q.H.m) :
    (input.readOrigin e).cost=4 :=readRetainedScalar_cost ..
@[simp] theorem readOrigin_val (input : RetainedMSTQuotient Q live) (e : Fin Q.H.m) :
    (input.readOrigin e).val=Q.origEdge e :=by
  rw [readOrigin,readRetainedScalar_val]
  exact input.origin_spec e
@[simp] theorem readKey_cost (input : RetainedMSTQuotient Q live) (e : Fin Q.H.m) :
    (input.readKey e).cost=8 :=by
  unfold readKey
  change (input.graph.readWeight e).cost+(input.readOrigin e).cost=8
  rw [ReadonlyGraphInput.readWeight_cost,readOrigin_cost]
@[simp] theorem readKey_val (input : RetainedMSTQuotient Q live) (e : Fin Q.H.m) :
    (input.readKey e).val=Q.edgeKey e :=by
  simp only [readKey,ReadonlyGraphInput.readWeight_val,readOrigin_val,QuotientGraph.edgeKey]

@[inline] def extend {α : Type} {length : ℕ} (input : RetainedMSTQuotient Q live)
    (allocation : RetainedScalarAllocation α length input.graph.arena live) :
    RetainedMSTQuotient Q (allocation.table.span::live) where
  graph:=input.graph.extend allocation
  origin:=input.origin
  origin_owned:=allocation.preserveOwnership input.origin input.origin_owned
  origin_spec:=input.origin_spec
end RetainedMSTQuotient

structure InitialRetainedMSTQuotient {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (connected : ∀x y : Fin G.n,G.Reachable x y) (positive : 1≤G.n) where
  ids : RetainedScalarAllocation (Fin G.m) input.mWord input.arena live
  ids_spec : ∀e : Fin input.mWord,ids.table.cells[e.val]'(by rw [ids.table.size_eq];exact e.isLt)=
    Fin.cast input.mWord_eq e

namespace InitialRetainedMSTQuotient
variable {capacity : ℕ} {G : Multigraph} {live : List (ScalarSpan capacity)}
    {input : ReadonlyGraphInput capacity G live}
    {connected : ∀x y : Fin G.n,G.Reachable x y} {positive : 1≤G.n}

@[inline] def retained (output : InitialRetainedMSTQuotient input connected positive) :
    RetainedMSTQuotient (QuotientGraph.ofGraph G connected positive) (output.ids.table.span::live) :=by
  let origin:=output.ids.table.castLength input.mWord_eq
  have owned : ScalarArrayOwnership (output.ids.table.span::live) origin :=
    RetainedScalarArray.castLength_owned _ _ output.ids.owned
  refine ⟨input.extend output.ids,origin,owned,?_⟩
  intro e
  have spec:=output.ids_spec (Fin.cast input.mWord_eq.symm e)
  change origin.cells[e.val]'_=e
  have back : Fin.cast input.mWord_eq (Fin.cast input.mWord_eq.symm e)=e :=Fin.ext rfl
  rw [back] at spec
  change output.ids.table.cells[e.val]'_=e at spec
  simpa only [origin,RetainedScalarArray.castLength_cells] using spec
end InitialRetainedMSTQuotient

noncomputable def buildInitialRetainedMSTQuotient {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (connected : ∀x y : Fin G.n,G.Reachable x y) (positive : 1≤G.n)
    (space : input.arena.cursor+3+input.mWord≤capacity) :
    Comp (InitialRetainedMSTQuotient input connected positive) :=by
  let ids:=generateRetainedScalarArray (.index G.m) input.arena live input.bounded input.disjoint
    input.mWord space (fun e=>Comp.emit .wordAdd (Fin.cast input.mWord_eq e))
  refine ⟨⟨ids.val,?_⟩,ids.trace⟩
  intro e
  exact generateRetainedScalarArray_at (.index G.m) input.arena live input.bounded input.disjoint
    input.mWord space (fun e=>Comp.emit .wordAdd (Fin.cast input.mWord_eq e)) e

theorem buildInitialRetainedMSTQuotient_cost {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (connected : ∀x y : Fin G.n,G.Reachable x y) (positive : 1≤G.n)
    (space : input.arena.cursor+3+input.mWord≤capacity) :
    (buildInitialRetainedMSTQuotient input connected positive space).cost≤10*input.mWord+15 :=by
  exact generateRetainedScalarArray_cost (.index G.m) input.arena live input.bounded input.disjoint
    input.mWord space (fun e=>Comp.emit .wordAdd (Fin.cast input.mWord_eq e)) 1 (fun _=>le_rfl)
end SSSP.Primitives
