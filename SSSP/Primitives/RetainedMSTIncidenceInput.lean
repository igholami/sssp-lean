import SSSP.Primitives.RetainedMSTQuotient
import SSSP.Primitives.RetainedIncidenceSemantics

/-! Wire the actual quotient columns into actual incidence construction. The
returned input retains the complete live inventory, cached dimension words,
original-edge column and all incidence source-coherence proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

namespace RetainedMSTQuotient
variable {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}

@[inline] def borrowIncidences (input : RetainedMSTQuotient Q live)
    (incidences : RetainedIncidences input.graph) :
    RetainedMSTQuotient Q (incidences.next.span::incidences.heads.span::live) where
  graph:=incidences.borrowInput
  origin:=input.origin
  origin_owned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input.origin_owned.1),incidences.next_owned.2⟩
  origin_spec:=input.origin_spec
end RetainedMSTQuotient

structure RetainedMSTIncidenceConstruction {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live) where
  incidences : RetainedIncidences input.graph
  coherent : ∀vertex : Fin Q.H.n,∀handle∈incidences.buckets.chain
    (Fin.cast incidences.nodeCount_eq.symm vertex),incidenceSourceSpec incidences.handleCount_eq handle=vertex

noncomputable def buildRetainedMSTIncidences {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live)
    (space : input.graph.arena.cursor+3+Q.H.n+3+2*Q.H.m≤capacity) :
    Comp (RetainedMSTIncidenceConstruction input) :=by
  let run:=buildRetainedIncidences input.graph space
  refine ⟨⟨run.val,?_⟩,run.trace⟩
  intro vertex handle member
  have chain:=buildRetainedIncidences_chain input.graph space vertex
  change handle∈(buildRetainedIncidences input.graph space).val.buckets.chain _ at member
  rw [chain] at member
  exact of_decide_eq_true (List.mem_filter.mp member).2

 theorem buildRetainedMSTIncidences_cost {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live)
    (space : input.graph.arena.cursor+3+Q.H.n+3+2*Q.H.m≤capacity) :
    (buildRetainedMSTIncidences input space).cost≤8*Q.H.n+66*Q.H.m+39 :=
  buildRetainedIncidences_cost input.graph space
end SSSP.Primitives
