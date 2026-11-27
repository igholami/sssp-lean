import SSSP.Outer.OuterGlobalTerminals
import SSSP.Local.ClassifiedEventCopies

/-! Materialize the endpoint map used by all global event streams. State
endpoints follow the actual part-to-global contraction table; auxiliary owner
IDs are shifted using word subtraction and addition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (out : OuterGlobalTerminals p index parts)

def outerTerminalEndpoint (v : Fin (n+G.n)) : Fin (out.partition.size+G.n) :=
  if hv : v.val < n then Fin.castAdd G.n (out.stateTerminal ⟨v.val,hv⟩)
  else Fin.natAdd out.partition.size ⟨v.val-n, by have hh := v.isLt; omega⟩

noncomputable def readOuterTerminalEndpoint (v : Fin (n+G.n)) : Comp (Fin (out.partition.size+G.n)) := by
  let test := Comp.emit .wordCmp (decide (v.val < n))
  let branch := Comp.emit .branch test.val
  let run : Comp (Fin (out.partition.size+G.n)) := if hv : branch.val = true then by
      have hv' : v.val < n := of_decide_eq_true hv
      let part := Comp.emit .arrayRead (parts.part ⟨v.val,hv'⟩)
      let terminal := Comp.emit .arrayRead (out.partition.part part.val)
      exact Comp.bind part fun _ => Comp.bind terminal fun global =>
        Comp.emit .wordAdd (Fin.castAdd G.n global)
    else by
      have hnot : ¬ v.val < n := by
        intro h
        exact hv (decide_eq_true h)
      let offset := Comp.emit .wordSub (v.val-n)
      have haux : offset.val < G.n := by have hh := v.isLt; change v.val-n < G.n; omega
      exact Comp.bind offset fun _ => Comp.emit .wordAdd (Fin.natAdd out.partition.size ⟨offset.val,haux⟩)
  exact { val := run.val, trace := test.trace ++ branch.trace ++ run.trace }

@[simp] theorem readOuterTerminalEndpoint_val (v : Fin (n+G.n)) :
    (readOuterTerminalEndpoint out v).val = outerTerminalEndpoint out v := by
  unfold readOuterTerminalEndpoint outerTerminalEndpoint
  by_cases hv : v.val < n <;> simp [hv, Comp.bind_val', Comp.emit_val, OuterGlobalTerminals.stateTerminal]

theorem readOuterTerminalEndpoint_cost (v : Fin (n+G.n)) :
    (readOuterTerminalEndpoint out v).cost ≤ 5 := by
  unfold readOuterTerminalEndpoint
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  split <;> simp [Comp.bind_cost', Comp.emit_cost, Comp.cost, Comp.emit]

noncomputable def buildOuterTerminalEndpointMap : Comp (Fin (n+G.n) → Fin (out.partition.size+G.n)) :=
  buildDependentTable (readOuterTerminalEndpoint out)

@[simp] theorem buildOuterTerminalEndpointMap_val (v : Fin (n+G.n)) :
    (buildOuterTerminalEndpointMap out).val v = outerTerminalEndpoint out v := by
  rw [buildOuterTerminalEndpointMap, buildDependentTable_val, readOuterTerminalEndpoint_val]

theorem buildOuterTerminalEndpointMap_cost :
    (buildOuterTerminalEndpointMap out).cost ≤ 7*(n+G.n) := by
  rw [buildOuterTerminalEndpointMap, buildDependentTable_cost]
  have hs : ∀ vs : List (Fin (n+G.n)),
      (vs.map fun v => (readOuterTerminalEndpoint out v).cost).sum ≤ 5*vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      have hh := readOuterTerminalEndpoint_cost out v
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hh := hs (List.finRange (n+G.n))
  simp only [List.length_finRange] at hh
  omega

noncomputable def relabelOuterGlobalEvents (mapping : Fin (n+G.n) → Fin (out.partition.size+G.n)) :
    List (ClassifiedJoinRecord p.support.grid (n+G.n)) →
      Comp (List (ClassifiedJoinRecord p.support.grid (out.partition.size+G.n)))
  | [] => Comp.pure []
  | e :: rest => Comp.bind (copyRelabeledClassifiedEvent mapping e) fun head =>
      Comp.bind (relabelOuterGlobalEvents mapping rest) fun tail => Comp.emit .arrayWrite (head :: tail)

@[simp] theorem relabelOuterGlobalEvents_cost
    (mapping : Fin (n+G.n) → Fin (out.partition.size+G.n))
    (events : List (ClassifiedJoinRecord p.support.grid (n+G.n))) :
    (relabelOuterGlobalEvents out mapping events).cost = 13*events.length := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [relabelOuterGlobalEvents, Comp.bind_cost', copyRelabeledClassifiedEvent_cost,
      Comp.emit_cost, List.length_cons, ih]
    omega

end SSSP.Outer
