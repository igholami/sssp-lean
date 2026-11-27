import SSSP.Outer.StoredNumericInnerOrdering

/-! A single stored inner event stream over the existing part IDs. Unaligned
blocks use adaptive local ordering; aligned and singleton blocks emit nothing.
The per-block results are retained in a dense cache and concatenated once. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

noncomputable def buildNumericInnerBlock (B : Fin stars.blocks.size) :
    Comp (List (StoredNumericInnerEvent prelude parts)) := by
  let aligned := Comp.emit .arrayRead (prelude.alignment.alignment.aligned B)
  let size := Comp.emit .arrayRead (columns.counts B.castSucc)
  let nonsingleton := Comp.emit .wordCmp (decide (2 ≤ size.val))
  let active := Comp.emit .wordBit (!aligned.val && nonsingleton.val)
  let branch := Comp.emit .branch active.val
  let run : Comp (List (StoredNumericInnerEvent prelude parts)) := if take : branch.val = true then by
      have hns : 2 ≤ columns.counts B.castSucc :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
      have hal : prelude.alignment.alignment.aligned B = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have hh : (!prelude.alignment.alignment.aligned B) = true := (Bool.and_eq_true_iff.mp take).1
        rw [h] at hh
        cases hh
      let selected := Comp.emit .arrayRead (stars.trees B).selection.selected
      let sources := readStoredNumericSignificantEdges prelude parts B selected.val (fun _ h => h)
      let ordered := Comp.bind sources fun records => Comp.map NumericInnerBlockOrder.events (orderNumericInnerBlock B hns records)
      exact {val := ordered.val,trace := selected.trace++ordered.trace}
    else Comp.pure []
  exact { val := run.val, trace := aligned.trace ++ size.trace ++ nonsingleton.trace ++ active.trace ++ branch.trace ++ run.trace }

theorem buildNumericInnerBlock_originals_perm
    (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B = false)
    (hns : 2 ≤ columns.counts B.castSucc) :
    ((buildNumericInnerBlock prelude parts B).val.map StoredNumericInnerEvent.original).Perm
      ((readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h => h)).val.map
        (fun source => (⟨B,source⟩ : (B : Fin stars.blocks.size) ×
          StoredNumericSignificantEdge prelude parts B))) := by
  have hp := (orderNumericInnerBlock B hns
    (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h => h)).val).val.originals_perm
  simpa only [buildNumericInnerBlock, Comp.emit_val, Comp.bind_val', Comp.map_val, Comp.map,
    hal, hns, decide_true, Bool.not_false, Bool.true_and, dite_true] using hp

noncomputable def appendNumericInnerEvents : List (StoredNumericInnerEvent prelude parts) →
    List (StoredNumericInnerEvent prelude parts) → Comp (List (StoredNumericInnerEvent prelude parts))
  | [], tail => Comp.pure tail
  | e :: rest, tail => Comp.bind (Comp.emit .arrayRead e) fun entry =>
      Comp.bind (appendNumericInnerEvents rest tail) fun suffix => Comp.emit .arrayWrite (entry :: suffix)

@[simp] theorem appendNumericInnerEvents_val (front tail : List (StoredNumericInnerEvent prelude parts)) :
    (appendNumericInnerEvents prelude parts front tail).val = front ++ tail := by
  induction front with
  | nil => rfl
  | cons e rest ih => simp only [appendNumericInnerEvents, Comp.bind_val', Comp.emit_val, ih, List.cons_append]

@[simp] theorem appendNumericInnerEvents_cost (front tail : List (StoredNumericInnerEvent prelude parts)) :
    (appendNumericInnerEvents prelude parts front tail).cost = 2*front.length := by
  induction front with
  | nil => rfl
  | cons e rest ih =>
    simp only [appendNumericInnerEvents, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

noncomputable def readNumericInnerBlockCache
    (cache : Fin stars.blocks.size → List (StoredNumericInnerEvent prelude parts)) :
    List (Fin stars.blocks.size) → Comp (List (StoredNumericInnerEvent prelude parts))
  | [] => Comp.pure []
  | B :: rest => Comp.bind (Comp.emit .arrayRead (cache B)) fun current =>
      Comp.bind (readNumericInnerBlockCache cache rest) fun tail => appendNumericInnerEvents prelude parts current tail

@[simp] theorem readNumericInnerBlockCache_val
    (cache : Fin stars.blocks.size → List (StoredNumericInnerEvent prelude parts))
    (blocks : List (Fin stars.blocks.size)) :
    (readNumericInnerBlockCache prelude parts cache blocks).val = blocks.flatMap cache := by
  induction blocks with
  | nil => rfl
  | cons B rest ih => simp only [readNumericInnerBlockCache, Comp.bind_val', Comp.emit_val,
      appendNumericInnerEvents_val, ih, List.flatMap_cons]

structure StoredNumericInnerStream where
  cache : Fin stars.blocks.size → List (StoredNumericInnerEvent prelude parts)
  events : List (StoredNumericInnerEvent prelude parts)
  events_eq : events = (List.finRange _).flatMap cache
  cache_eq : ∀ B, cache B = (buildNumericInnerBlock prelude parts B).val

noncomputable def buildStoredNumericInnerStream : Comp (StoredNumericInnerStream prelude parts) :=
  let cache := buildDependentTable (buildNumericInnerBlock prelude parts)
  let events := readNumericInnerBlockCache prelude parts cache.val (List.finRange _)
  { val := {
      cache := cache.val
      events := events.val
      events_eq := readNumericInnerBlockCache_val prelude parts cache.val (List.finRange _)
      cache_eq := buildDependentTable_val (buildNumericInnerBlock prelude parts) }
    trace := cache.trace ++ events.trace }

end SSSP.Outer
