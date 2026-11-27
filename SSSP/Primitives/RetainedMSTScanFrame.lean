import SSSP.Primitives.RetainedMSTIncidenceReference
import SSSP.Primitives.RetainedMSTIncidenceCost

/-! A frontier with an erased paper invariant. The existential scan history
is a proposition: no runtime list is constructed or stored by this frame. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedMSTScanFrame {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live)
    (visited : RetainedScalarArray capacity ℕ Q.H.n) (growth : ℕ) (current : Fin Q.H.n) where
  state : RetainedMSTGrowthState Q.H
  frontier : ∃done,ScanInv Q growth (mstOwnerView visited) current done state.reference

namespace RetainedMSTScanFrame
variable {capacity count : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} {input : RetainedMSTQuotient Q live}
    {visited : RetainedScalarArray capacity ℕ Q.H.n} {growth : ℕ} {current : Fin Q.H.n}

theorem consistent (frame : RetainedMSTScanFrame input visited growth current) :
    RetainedMSTBestConsistent input frame.state :=by
  obtain ⟨done,invariant⟩:=frame.frontier
  exact retainedMSTBestConsistent_of_scanInv input frame.state growth _ current done invariant

@[inline] noncomputable def inspect (frame : RetainedMSTScanFrame input visited growth current)
    (count_eq : count=2*Q.H.m) (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth) (handle : Fin count)
    (source : incidenceSourceSpec count_eq handle=current) :
    Comp (RetainedMSTScanFrame input visited growth current) :=by
  let run:=inspectRetainedMSTIncidence input count_eq visited visited_owned growthCode handle frame.state
  refine ⟨⟨run.val,?_⟩,run.trace⟩
  obtain ⟨done,invariant⟩:=frame.frontier
  refine ⟨incidenceEdgeSpec count_eq handle::done,?_⟩
  have old:=scanIncEdges_invariant Q growth (mstOwnerView visited) current atGrowth
    [incidenceEdgeSpec count_eq handle] done frame.state.reference
    (by intro edge member;have same:=List.mem_singleton.mp member;subst edge
        exact incidence_source_incident count_eq handle current source) invariant
  have same:=inspectRetainedMSTIncidence_reference input count_eq visited visited_owned growth growthCode
    code_eq current handle source frame.state
  change ScanInv Q growth (mstOwnerView visited) current _ run.val.reference
  rw [same]
  exact old

@[simp] theorem inspect_state (frame : RetainedMSTScanFrame input visited growth current)
    (count_eq : count=2*Q.H.m) (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth) (handle : Fin count)
    (source : incidenceSourceSpec count_eq handle=current) :
    (frame.inspect count_eq visited_owned growthCode code_eq atGrowth handle source).val.state=
      (inspectRetainedMSTIncidence input count_eq visited visited_owned growthCode handle frame.state).val :=rfl

theorem inspect_amortized (frame : RetainedMSTScanFrame input visited growth current)
    (count_eq : count=2*Q.H.m) (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth) (handle : Fin count)
    (source : incidenceSourceSpec count_eq handle=current) :
    (frame.inspect count_eq visited_owned growthCode code_eq atGrowth handle source).cost+
      fibonacciHeapOverhead*(8*(frame.inspect count_eq visited_owned growthCode code_eq atGrowth
        handle source).val.state.heap.potential)≤
      fibonacciHeapOverhead*(8*frame.state.heap.potential)+
        2*initializableArrayOverhead+40*fibonacciHeapOverhead+38 :=
  inspectRetainedMSTIncidence_amortized input count_eq visited visited_owned growthCode handle frame.state
    frame.consistent
end RetainedMSTScanFrame
end SSSP.Primitives
