import SSSP.Outer.OuterAlignedBlockClasses
import SSSP.Outer.OuterActivationClasses
import SSSP.Outer.OuterCorridorClasses
import SSSP.Outer.OuterTerminalRelabeling

/-! Actual global event assembly: per-state activations, retained corridor
edges and significant aligned-block MST events share the returned global grid.
Endpoint rewriting contracts unaligned blocks before Kruskal reconstruction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

noncomputable def buildOuterAlignedClasses (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n) (trees : OuterBlockSelections D cert hmst) :
    List (Fin (outerRadialParams D cert hmst).numBlocks) →
      Comp (List (ClassifiedJoinRecord p.support.grid (n+G.n)))
  | [] => Comp.pure []
  | B :: rest =>
      let flag := Comp.emit .arrayRead (p.inputs.aligned B)
      let branch := Comp.emit .branch flag.val
      let current := if h : branch.val = true then
        buildOuterNamedBlockClasses p index B (show p.inputs.aligned B = true from h) (trees B).selected
        else Comp.pure []
      let tail := buildOuterAlignedClasses p index trees rest
      let combined := appendClassifiedEvents current.val tail.val
      { val := combined.val, trace := flag.trace ++ branch.trace ++ current.trace ++ tail.trace ++ combined.trace }

theorem buildOuterAlignedClasses_originals (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n) (trees : OuterBlockSelections D cert hmst)
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (buildOuterAlignedClasses p index trees blocks).val.map ClassifiedJoinRecord.original =
      blocks.flatMap (fun B => if p.inputs.aligned B then
        (trees B).selected.filterMap (outerBlockEventAbove p index B) else []) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [buildOuterAlignedClasses, appendClassifiedEvents_val, List.map_append, List.flatMap_cons]
    split
    · rename_i hf
      have hflag : p.inputs.aligned B = true := hf
      simp only [hflag, ite_true, buildOuterNamedBlockClasses_originals, ih]
    · rename_i hf
      have hflag : p.inputs.aligned B = false := Bool.eq_false_iff.mpr hf
      simp only [hflag, Bool.false_eq_true, ite_false, Comp.pure_val, List.map_nil, ih]

noncomputable def buildOuterGlobalEvents (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
    (terminals : OuterGlobalTerminals p index parts)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v))
    (cuts : List (Fin G.m)) (hcuts : ∀ e ∈ cuts, e ∈ D.cutEdges) :
    Comp (List (ClassifiedJoinRecord p.support.grid (terminals.partition.size+G.n))) :=
  Comp.bind (buildOuterActivationClasses p index threshold hthreshold (List.finRange n)) fun activations =>
  Comp.bind (buildOuterCorridorClasses p n cuts hcuts) fun corridors =>
  Comp.bind (buildOuterAlignedClasses p index terminals.trees (List.finRange _)) fun blocks =>
  Comp.bind (appendClassifiedEvents activations corridors) fun first =>
  Comp.bind (appendClassifiedEvents first blocks) fun events =>
  Comp.bind (buildOuterTerminalEndpointMap terminals) fun mapping =>
    relabelOuterGlobalEvents terminals mapping events

structure OuterGlobalClassForest (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index) where
  terminals : OuterGlobalTerminals p index parts
  events : List (ClassifiedJoinRecord p.support.grid (terminals.partition.size+G.n))
  forest : ClassedJoinForest events

noncomputable def buildOuterGlobalClassForest (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v))
    (cuts : List (Fin G.m)) (hcuts : ∀ e ∈ cuts, e ∈ D.cutEdges) :
    Comp (OuterGlobalClassForest p index parts) :=
  Comp.bind (buildOuterGlobalTerminals p index parts) fun terminals =>
    let events := buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts
    let forest := buildClassedJoinForest events.val
    { val := ⟨terminals, events.val, forest.val⟩, trace := events.trace ++ forest.trace }

end SSSP.Outer
