import SSSP.Outer.StoredNumericGlobalEvents
import SSSP.Outer.StoredNumericEventCount
import SSSP.Outer.StoredNumericInnerStreams
import SSSP.Outer.StoredNumericGlobalTerminalCost

/-! Executed numeric event counts and block costs follow selected-MST list
cardinalities. There is no supplied event budget. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

variable (terminals : StoredNumericGlobalTerminals prelude parts)

 theorem buildStoredNumericCorridorClasses_length (cuts : List (Fin G.m))
    (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    (buildStoredNumericCorridorClasses prelude cuts hcuts).val.length=cuts.length := by
  have h := congrArg List.length (buildStoredNumericCorridorClasses_originals prelude cuts hcuts)
  simpa only [List.length_map] using h

@[simp] theorem relabelNumericGlobalEvents_length
    (mapping : Fin (prep.special.size+G.n) → Fin (terminals.partition.size+G.n))
    (events : List (ClassifiedJoinRecord prelude.result.support.grid (prep.special.size+G.n))) :
    (relabelNumericGlobalEvents terminals mapping events).val.length=events.length := by
  induction events with
  | nil => rfl
  | cons e rest ih => simp only [relabelNumericGlobalEvents,Comp.bind_val',Comp.emit_val,List.length_cons,ih]

 theorem buildStoredNumericGlobalEvents_length
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    (buildStoredNumericGlobalEvents prelude parts terminals cuts hcuts).val.length ≤
      prep.special.size+cuts.length+((List.finRange _).map (fun B => (stars.trees B).selection.selected.length)).sum := by
  have ha := buildStoredNumericActivationClasses_length prep stars base prelude (List.finRange prep.special.size)
  have hb := buildStoredNumericAlignedClasses_length prelude parts (List.finRange _)
  simp only [List.length_finRange] at ha
  unfold buildStoredNumericGlobalEvents
  simp only [Comp.bind_val',relabelNumericGlobalEvents_length,appendClassifiedEvents_val,List.length_append,
    buildStoredNumericCorridorClasses_length]
  omega

 theorem buildStoredNumericGlobalEvents_cost
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    (buildStoredNumericGlobalEvents prelude parts terminals cuts hcuts).cost ≤
      (73+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*prep.special.size+
      (50+32*(Nat.clog 2 (prelude.result.support.grid.len+2)+1))*cuts.length+
      (76+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*
        ((List.finRange _).map (fun B => (stars.trees B).selection.selected.length)).sum+
      7*G.n+3*stars.blocks.size := by
  let activations := buildStoredNumericActivationClasses prep stars base prelude (List.finRange prep.special.size)
  let corridors := buildStoredNumericCorridorClasses prelude cuts hcuts
  let blocks := buildStoredNumericAlignedClasses prelude parts (List.finRange _)
  let first := appendClassifiedEvents activations.val corridors.val
  let events := appendClassifiedEvents first.val blocks.val
  let mapping := buildNumericTerminalEndpointMap terminals
  have ha := buildStoredNumericActivationClasses_cost prep stars base prelude (List.finRange prep.special.size)
  have hal := buildStoredNumericActivationClasses_length prep stars base prelude (List.finRange prep.special.size)
  have hc := buildStoredNumericCorridorClasses_cost prelude cuts hcuts
  have hcl := buildStoredNumericCorridorClasses_length prelude cuts hcuts
  have hb := buildStoredNumericAlignedClasses_cost prelude parts (List.finRange _)
  have hbl := buildStoredNumericAlignedClasses_length prelude parts (List.finRange _)
  have hm := buildNumericTerminalEndpointMap_cost terminals
  have hf := appendClassifiedEvents_cost activations.val corridors.val
  have he := appendClassifiedEvents_cost first.val blocks.val
  have hr := relabelNumericGlobalEvents_cost terminals mapping.val events.val
  have hfl : first.val.length=activations.val.length+corridors.val.length := by
    rw [appendClassifiedEvents_val,List.length_append]
  have hel : events.val.length=activations.val.length+corridors.val.length+blocks.val.length := by
    rw [appendClassifiedEvents_val,List.length_append,hfl]
  change activations.cost≤_ at ha
  change activations.val.length≤_ at hal
  change corridors.cost≤_ at hc
  change corridors.val.length=_ at hcl
  change blocks.cost≤_ at hb
  change blocks.val.length≤_ at hbl
  change mapping.cost≤_ at hm
  change first.cost=_ at hf
  change events.cost=_ at he
  simp only [List.length_finRange] at ha hal hb
  rw [hfl] at he
  rw [hel] at hr
  unfold buildStoredNumericGlobalEvents
  simp only [Comp.bind_cost']
  change activations.cost+(corridors.cost+(blocks.cost+(first.cost+(events.cost+
    (mapping.cost+(relabelNumericGlobalEvents terminals mapping.val events.val).cost))))) ≤ _
  nlinarith only [ha,hal,hc,hcl,hb,hbl,hm,hf,he,hr]

end SSSP.Outer
