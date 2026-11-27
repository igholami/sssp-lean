import SSSP.Local.RetainedOwnerSubtreeCountRun
import SSSP.Local.RetainedOwnerSubtreeCountReset

/-! Two linear passes reuse the existing pending column for A₀ subtree counts.
Both passes consume the actual returned node-count word. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def buildSubtreeCounts (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) : Comp (State input) :=
  input.graph.readNodeCount.bindCertified fun count same =>
    have bound : count ≤ input.graph.nWord :=by
      rw [ReadonlyGraphInput.readNodeCount_val] at same
      rw [same,input.graph.nWord_eq]
    Comp.bind (Comp.emit .wordAdd (0+0)) fun zeroWord =>
    Comp.bind (Comp.invoke fun _=>resetSubtreeCounts input zeroWord count bound initial) fun reset =>
      Comp.invoke fun _=>runSubtreeCounts input count bound reset

 theorem buildSubtreeCounts_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) : (buildSubtreeCounts input initial).cost ≤ 43*input.graph.nWord+8 :=by
  unfold buildSubtreeCounts
  simp only [Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,ReadonlyGraphInput.readNodeCount_val,
    Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Nat.zero_add,Comp.invoke_cost,Comp.invoke_val]
  have resetBound:=resetSubtreeCounts_cost input 0 G.n (by rw [input.graph.nWord_eq]) initial
  have runBound:=runSubtreeCounts_cost input G.n (by rw [input.graph.nWord_eq])
    (resetSubtreeCounts input 0 G.n (by rw [input.graph.nWord_eq]) initial).val
  conv_rhs=>rw [input.graph.nWord_eq]
  omega

end SSSP.Local.RetainedOwnerResidual
