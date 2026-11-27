import SSSP.Primitives.RetainedIncidencesCost
import SSSP.Primitives.HandleBucketSemantics

/-! Current graph input and addressed head/link/neighbor readers after actual
incidence construction. Every returned runtime word is read or decoded by
charged primitives; the bucket-chain view is used only by proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedIncidences
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {live : List (ScalarSpan capacity)}
    {input : ReadonlyGraphInput capacity G live}

@[inline] def borrowInput (incidences : RetainedIncidences input) :
    ReadonlyGraphInput capacity G (incidences.next.span::incidences.heads.span::live) := {
  arena:=incidences.after
  nWord:=incidences.nodeCountWord
  mWord:=input.mWord
  nWord_eq:=incidences.nodeCount_eq
  mWord_eq:=input.mWord_eq
  node_bound:=by rw [incidences.nodeCount_eq];rw [←input.nWord_eq];exact input.node_bound
  edge_bound:=input.edge_bound
  source:=input.source
  target:=input.target
  weight:=input.weight
  source_owned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input.source_owned.1),incidences.next_owned.2⟩
  target_owned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input.target_owned.1),incidences.next_owned.2⟩
  weight_owned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input.weight_owned.1),incidences.next_owned.2⟩
  bounded:=incidences.bounded
  disjoint:=incidences.next_owned.2
  columns_disjoint:=input.columns_disjoint
  source_spec:=input.source_spec
  target_spec:=input.target_spec
  weight_spec:=input.weight_spec }

@[inline] def first (incidences : RetainedIncidences input) (vertex : Fin G.n) : Comp ℕ :=
  readRetainedScalar incidences.heads incidences.heads_owned (Fin.cast incidences.nodeCount_eq.symm vertex)

@[inline] def follow (incidences : RetainedIncidences input) (handle : Fin incidences.handleCountWord) : Comp ℕ :=
  readRetainedScalar incidences.next incidences.next_owned handle

@[inline] def neighbor (incidences : RetainedIncidences input) (handle : Fin incidences.handleCountWord) : Comp (Fin G.n) :=
  readRetainedIncidenceTarget incidences.borrowInput incidences.handleCount_eq handle

@[simp] theorem first_cost (incidences : RetainedIncidences input) (vertex : Fin G.n) :
    (incidences.first vertex).cost=4 :=readRetainedScalar_cost ..
@[simp] theorem follow_cost (incidences : RetainedIncidences input) (handle : Fin incidences.handleCountWord) :
    (incidences.follow handle).cost=4 :=readRetainedScalar_cost ..
@[simp] theorem neighbor_cost (incidences : RetainedIncidences input) (handle : Fin incidences.handleCountWord) :
    (incidences.neighbor handle).cost=8 :=readRetainedIncidenceTarget_cost ..

@[simp] theorem first_val (incidences : RetainedIncidences input) (vertex : Fin G.n) :
    (incidences.first vertex).val=incidences.buckets.head (Fin.cast incidences.nodeCount_eq.symm vertex) :=by
  rw [first,readRetainedScalar_val]
  rfl

@[simp] theorem follow_val (incidences : RetainedIncidences input) (handle : Fin incidences.handleCountWord) :
    (incidences.follow handle).val=incidences.buckets.link handle :=by
  rw [follow,readRetainedScalar_val]
  rfl

theorem first_le (incidences : RetainedIncidences input) (vertex : Fin G.n) :
    (incidences.first vertex).val≤ incidences.handleCountWord :=by rw [first_val];exact incidences.buckets.head_le _

theorem follow_le (incidences : RetainedIncidences input) (handle : Fin incidences.handleCountWord) :
    (incidences.follow handle).val≤ incidences.handleCountWord :=by rw [follow_val];exact incidences.buckets.next_le _

theorem first_chain (incidences : RetainedIncidences input) (vertex : Fin G.n) :
    incidences.buckets.chainFrom (incidences.first vertex).val=
      incidences.buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex) :=by rw [first_val];rfl
end SSSP.Primitives.RetainedIncidences
