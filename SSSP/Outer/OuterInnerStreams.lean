import SSSP.Outer.OuterInnerOrdering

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
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (trees : OuterBlockSelections D cert hmst)

noncomputable def buildOuterInnerBlock (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    Comp (List (OuterInnerEvent p index parts trees)) := by
  let aligned := Comp.emit .arrayRead (p.inputs.aligned B)
  let size := Comp.emit .arrayRead (blockSize (outerRadialParams D cert hmst) B)
  let nonsingleton := Comp.emit .wordCmp (decide (2 ≤ size.val))
  let active := Comp.emit .wordBit (!aligned.val && nonsingleton.val)
  let branch := Comp.emit .branch active.val
  let run : Comp (List (OuterInnerEvent p index parts trees)) := if take : branch.val = true then by
      have hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
      have hal : p.inputs.aligned B = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have hh : (!p.inputs.aligned B) = true := (Bool.and_eq_true_iff.mp take).1
        rw [h] at hh
        cases hh
      let sources := readOuterInnerSources p index parts trees B hal hns (trees B).selected (fun _ h => h)
      exact Comp.bind sources fun records => Comp.map OuterInnerBlockOrder.events (orderOuterInnerBlock B hns records)
    else Comp.pure []
  exact { val := run.val, trace := aligned.trace ++ size.trace ++ nonsingleton.trace ++ active.trace ++ branch.trace ++ run.trace }

theorem buildOuterInnerBlock_originals_perm
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = false)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) :
    ((buildOuterInnerBlock p index parts trees B).val.map OuterInnerEvent.original).Perm
      ((readOuterInnerSources p index parts trees B hal hns (trees B).selected (fun _ h => h)).val.map
        (fun source => (⟨B,source⟩ : (B : Fin (outerRadialParams D cert hmst).numBlocks) ×
          OuterInnerSource p index parts trees B))) := by
  have hp := (orderOuterInnerBlock B hns
    (readOuterInnerSources p index parts trees B hal hns (trees B).selected (fun _ h => h)).val).val.originals_perm
  simpa only [buildOuterInnerBlock, Comp.emit_val, Comp.bind_val', Comp.map_val, Comp.map,
    hal, hns, decide_true, Bool.not_false, Bool.true_and, dite_true] using hp

noncomputable def appendOuterInnerEvents : List (OuterInnerEvent p index parts trees) →
    List (OuterInnerEvent p index parts trees) → Comp (List (OuterInnerEvent p index parts trees))
  | [], tail => Comp.pure tail
  | e :: rest, tail => Comp.bind (Comp.emit .arrayRead e) fun entry =>
      Comp.bind (appendOuterInnerEvents rest tail) fun suffix => Comp.emit .arrayWrite (entry :: suffix)

@[simp] theorem appendOuterInnerEvents_val (front tail : List (OuterInnerEvent p index parts trees)) :
    (appendOuterInnerEvents p index parts trees front tail).val = front ++ tail := by
  induction front with
  | nil => rfl
  | cons e rest ih => simp only [appendOuterInnerEvents, Comp.bind_val', Comp.emit_val, ih, List.cons_append]

@[simp] theorem appendOuterInnerEvents_cost (front tail : List (OuterInnerEvent p index parts trees)) :
    (appendOuterInnerEvents p index parts trees front tail).cost = 2*front.length := by
  induction front with
  | nil => rfl
  | cons e rest ih =>
    simp only [appendOuterInnerEvents, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

noncomputable def readOuterInnerBlockCache
    (cache : Fin (outerRadialParams D cert hmst).numBlocks → List (OuterInnerEvent p index parts trees)) :
    List (Fin (outerRadialParams D cert hmst).numBlocks) → Comp (List (OuterInnerEvent p index parts trees))
  | [] => Comp.pure []
  | B :: rest => Comp.bind (Comp.emit .arrayRead (cache B)) fun current =>
      Comp.bind (readOuterInnerBlockCache cache rest) fun tail => appendOuterInnerEvents p index parts trees current tail

@[simp] theorem readOuterInnerBlockCache_val
    (cache : Fin (outerRadialParams D cert hmst).numBlocks → List (OuterInnerEvent p index parts trees))
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (readOuterInnerBlockCache p index parts trees cache blocks).val = blocks.flatMap cache := by
  induction blocks with
  | nil => rfl
  | cons B rest ih => simp only [readOuterInnerBlockCache, Comp.bind_val', Comp.emit_val,
      appendOuterInnerEvents_val, ih, List.flatMap_cons]

structure OuterInnerStream where
  cache : Fin (outerRadialParams D cert hmst).numBlocks → List (OuterInnerEvent p index parts trees)
  events : List (OuterInnerEvent p index parts trees)
  events_eq : events = (List.finRange _).flatMap cache
  cache_eq : ∀ B, cache B = (buildOuterInnerBlock p index parts trees B).val

noncomputable def buildOuterInnerStream : Comp (OuterInnerStream p index parts trees) :=
  let cache := buildDependentTable (buildOuterInnerBlock p index parts trees)
  let events := readOuterInnerBlockCache p index parts trees cache.val (List.finRange _)
  { val := {
      cache := cache.val
      events := events.val
      events_eq := readOuterInnerBlockCache_val p index parts trees cache.val (List.finRange _)
      cache_eq := buildDependentTable_val (buildOuterInnerBlock p index parts trees) }
    trace := cache.trace ++ events.trace }

end SSSP.Outer
