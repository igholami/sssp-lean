import SSSP.Outer.OuterInnerStreams
import SSSP.Primitives.StoredBucketOrder
import SSSP.Primitives.KruskalMergeQueries
import SSSP.Primitives.KruskalEventEnumeration

/-! One inner Kruskal forest on existing part IDs. Integer local-class keys
may interleave disjoint blocks; runtime heights are copied from the actual
per-block sorting/grid algorithms. No global real sort or integer-to-real
conversion is used. -/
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

noncomputable def copyOuterInnerRounded : List (OuterInnerEvent p index parts trees) →
    Comp (List (WeightedMergeRecord parts.size))
  | [] => Comp.pure []
  | e :: rest =>
      Comp.bind (Comp.emit .arrayRead e.original.2.source) fun source =>
      Comp.bind (Comp.emit .arrayRead e.original.2.target) fun target =>
      Comp.bind (Comp.emit .arrayRead e.lower) fun lower =>
      Comp.bind (Comp.emitN .arrayWrite 3 (source,target,lower)) fun record =>
      Comp.bind (copyOuterInnerRounded rest) fun tail => Comp.emit .arrayWrite (record :: tail)

@[simp] theorem copyOuterInnerRounded_val (events : List (OuterInnerEvent p index parts trees)) :
    (copyOuterInnerRounded p index parts trees events).val = events.map (OuterInnerEvent.rounded p index parts trees) := by
  induction events with
  | nil => rfl
  | cons e rest ih => simp only [copyOuterInnerRounded, Comp.bind_val', Comp.emit_val,
      Comp.emitN_val, ih, List.map_cons, OuterInnerEvent.rounded]

@[simp] theorem copyOuterInnerRounded_cost (events : List (OuterInnerEvent p index parts trees)) :
    (copyOuterInnerRounded p index parts trees events).cost = 7*events.length := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [copyOuterInnerRounded, Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost,
      Comp.emit_val, Comp.emitN_val, ih, List.length_cons]
    omega

noncomputable def readOuterInnerNodeClass (base : ℕ) (ordered : List (OuterInnerEvent p index parts trees))
    (v : Fin (base+ordered.length)) : Comp (Option ℕ) := by
  let test := Comp.emit .wordCmp (decide (v.val < base))
  let branch := Comp.emit .branch test.val
  let run : Comp (Option ℕ) := if hv : branch.val = true then Comp.pure none else by
      have hnot : ¬ v.val < base := by intro h; exact hv (decide_eq_true h)
      let offset := Comp.emit .wordSub (v.val-base)
      have hbound : offset.val < ordered.length := by
        change v.val-base < ordered.length
        have hh := v.isLt
        omega
      let classID := Comp.emit .arrayRead ordered[offset.val].classID.val
      exact Comp.bind offset fun _ => Comp.bind classID fun value => Comp.emit .arrayWrite (some value)
  exact { val := run.val, trace := test.trace ++ branch.trace ++ run.trace }

theorem readOuterInnerNodeClass_cost (base : ℕ) (ordered : List (OuterInnerEvent p index parts trees))
    (v : Fin (base+ordered.length)) :
    (readOuterInnerNodeClass p index parts trees base ordered v).cost ≤ 5 := by
  unfold readOuterInnerNodeClass
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  split
  · change 1+1+0 ≤ 5; decide
  · simp [Comp.bind_cost', Comp.emit_cost, Comp.cost, Comp.emit]

noncomputable def buildOuterInnerNodeClasses (base : ℕ) (ordered : List (OuterInnerEvent p index parts trees)) :
    Comp (Fin (base+ordered.length) → Option ℕ) :=
  buildDependentTable (readOuterInnerNodeClass p index parts trees base ordered)

theorem buildOuterInnerNodeClasses_cost (base : ℕ) (ordered : List (OuterInnerEvent p index parts trees)) :
    (buildOuterInnerNodeClasses p index parts trees base ordered).cost ≤ 7*(base+ordered.length) := by
  rw [buildOuterInnerNodeClasses, buildDependentTable_cost]
  have hs : ∀ vs : List (Fin (base+ordered.length)),
      (vs.map fun v => (readOuterInnerNodeClass p index parts trees base ordered v).cost).sum ≤ 5*vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      have hc := readOuterInnerNodeClass_cost p index parts trees base ordered v
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hh := hs (List.finRange (base+ordered.length))
  simp only [List.length_finRange] at hh
  omega

structure OuterInnerForest where
  stream : OuterInnerStream p index parts trees
  ordered : List (OuterInnerEvent p index parts trees)
  ordered_perm : ordered.Perm stream.events
  class_order : ordered.Pairwise (fun a b => a.classID ≤ b.classID)
  records : List (WeightedMergeRecord parts.size)
  records_eq : records = ordered.map (OuterInnerEvent.rounded p index parts trees)
  index : KruskalMergeIndex parts.size (parts.size+records.length)
  classes : Fin (parts.size+records.length) → Option ℕ

noncomputable def buildOuterInnerForest : Comp (OuterInnerForest p index parts trees) := by
  let stream := buildOuterInnerStream p index parts trees
  let ordered := storedBucketOrder OuterInnerEvent.classID stream.val.events
  let records := copyOuterInnerRounded p index parts trees ordered.val
  let leaves := buildEnumeratedKruskalLeaves records.val
  let events := enumerateKruskalEvents records.val
  have hfloor : ∀ e ∈ events.val, ∀ r, (leaves.val r).val < e.node.val := by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor records.val
  let forest := buildKruskalMergeIndex leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
  let classes := buildOuterInnerNodeClasses p index parts trees parts.size ordered.val
  have hlength : records.val.length = ordered.val.length := by rw [copyOuterInnerRounded_val, List.length_map]
  exact {
    val := {
      stream := stream.val
      ordered := ordered.val
      ordered_perm := storedBucketOrder_perm OuterInnerEvent.classID stream.val.events
      class_order := storedBucketOrder_sorted OuterInnerEvent.classID stream.val.events
      records := records.val
      records_eq := copyOuterInnerRounded_val p index parts trees ordered.val
      index := forest.val
      classes := fun v => classes.val ⟨v.val, by rw [← hlength]; exact v.isLt⟩ }
    trace := stream.trace ++ ordered.trace ++ records.trace ++ leaves.trace ++ events.trace ++ forest.trace ++ classes.trace }

end SSSP.Outer
