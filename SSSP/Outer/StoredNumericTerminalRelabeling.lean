import SSSP.Outer.StoredNumericGlobalTerminals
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
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {grid : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData grid}
  (out : StoredNumericGlobalTerminals grid parts)

def numericTerminalEndpoint (v : Fin (prep.special.size+G.n)) : Fin (out.partition.size+G.n) :=
  if hv : v.val < prep.special.size then Fin.castAdd G.n (out.stateTerminal ⟨v.val,hv⟩)
  else Fin.natAdd out.partition.size ⟨v.val-prep.special.size, by have hh := v.isLt; omega⟩

noncomputable def readNumericTerminalEndpoint (v : Fin (prep.special.size+G.n)) : Comp (Fin (out.partition.size+G.n)) := by
  let test := Comp.emit .wordCmp (decide (v.val < prep.special.size))
  let branch := Comp.emit .branch test.val
  let run : Comp (Fin (out.partition.size+G.n)) := if hv : branch.val = true then by
      have hv' : v.val < prep.special.size := of_decide_eq_true hv
      let part := Comp.emit .arrayRead (parts.components.part ⟨v.val,hv'⟩)
      let terminal := Comp.emit .arrayRead (out.partition.part part.val)
      exact Comp.bind part fun _ => Comp.bind terminal fun global =>
        Comp.emit .wordAdd (Fin.castAdd G.n global)
    else by
      have hnot : ¬ v.val < prep.special.size := by
        intro h
        exact hv (decide_eq_true h)
      let offset := Comp.emit .wordSub (v.val-prep.special.size)
      have haux : offset.val < G.n := by have hh := v.isLt; change v.val-prep.special.size < G.n; omega
      exact Comp.bind offset fun _ => Comp.emit .wordAdd (Fin.natAdd out.partition.size ⟨offset.val,haux⟩)
  exact { val := run.val, trace := test.trace ++ branch.trace ++ run.trace }

@[simp] theorem readNumericTerminalEndpoint_val (v : Fin (prep.special.size+G.n)) :
    (readNumericTerminalEndpoint out v).val = numericTerminalEndpoint out v := by
  unfold readNumericTerminalEndpoint numericTerminalEndpoint
  by_cases hv : v.val < prep.special.size <;> simp [hv, Comp.bind_val', Comp.emit_val, StoredNumericGlobalTerminals.stateTerminal]

theorem readNumericTerminalEndpoint_cost (v : Fin (prep.special.size+G.n)) :
    (readNumericTerminalEndpoint out v).cost ≤ 5 := by
  unfold readNumericTerminalEndpoint
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  split <;> simp [Comp.bind_cost', Comp.emit_cost, Comp.cost, Comp.emit]

noncomputable def buildNumericTerminalEndpointMap : Comp (Fin (prep.special.size+G.n) → Fin (out.partition.size+G.n)) :=
  buildDependentTable (readNumericTerminalEndpoint out)

@[simp] theorem buildNumericTerminalEndpointMap_val (v : Fin (prep.special.size+G.n)) :
    (buildNumericTerminalEndpointMap out).val v = numericTerminalEndpoint out v := by
  rw [buildNumericTerminalEndpointMap, buildDependentTable_val, readNumericTerminalEndpoint_val]

theorem buildNumericTerminalEndpointMap_cost :
    (buildNumericTerminalEndpointMap out).cost ≤ 7*(prep.special.size+G.n) := by
  rw [buildNumericTerminalEndpointMap, buildDependentTable_cost]
  have hs : ∀ vs : List (Fin (prep.special.size+G.n)),
      (vs.map fun v => (readNumericTerminalEndpoint out v).cost).sum ≤ 5*vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      have hh := readNumericTerminalEndpoint_cost out v
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hh := hs (List.finRange (prep.special.size+G.n))
  simp only [List.length_finRange] at hh
  omega

noncomputable def relabelNumericGlobalEvents (mapping : Fin (prep.special.size+G.n) → Fin (out.partition.size+G.n)) :
    List (ClassifiedJoinRecord grid.result.support.grid (prep.special.size+G.n)) →
      Comp (List (ClassifiedJoinRecord grid.result.support.grid (out.partition.size+G.n)))
  | [] => Comp.pure []
  | e :: rest => Comp.bind (copyRelabeledClassifiedEvent mapping e) fun head =>
      Comp.bind (relabelNumericGlobalEvents mapping rest) fun tail => Comp.emit .arrayWrite (head :: tail)

@[simp] theorem relabelNumericGlobalEvents_cost
    (mapping : Fin (prep.special.size+G.n) → Fin (out.partition.size+G.n))
    (events : List (ClassifiedJoinRecord grid.result.support.grid (prep.special.size+G.n))) :
    (relabelNumericGlobalEvents out mapping events).cost = 13*events.length := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [relabelNumericGlobalEvents, Comp.bind_cost', copyRelabeledClassifiedEvent_cost,
      Comp.emit_cost, List.length_cons, ih]
    omega

end SSSP.Outer
