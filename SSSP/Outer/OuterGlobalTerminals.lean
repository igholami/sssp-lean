import SSSP.Outer.StoredOuterPartPartition
import SSSP.Outer.OuterGridConstruction
import SSSP.Primitives.BucketConstruction

/-! Contract unaligned ordinary blocks on top of the computed subthreshold
part IDs. Dense global IDs and their member-part lists come from actual UF
and bucket passes. The selected block trees are retained for later expansion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)

noncomputable def outerBlockPart (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (v : Fin (blockMultigraph (outerRadialParams D cert hmst) B).n) : Fin parts.size :=
  parts.part (index (.ord (blockStateEquiv _ B v).val))

noncomputable def readOuterGlobalBlockEdges (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) →
      Comp (List (Fin parts.size × Fin parts.size))
  | [] => Comp.pure []
  | e :: rest =>
      let H := blockMultigraph (outerRadialParams D cert hmst) B
      Comp.bind (Comp.emit .arrayRead (H.u e)) fun u =>
      Comp.bind (Comp.emit .arrayRead (H.v e)) fun v =>
      Comp.bind (Comp.emit .arrayRead (index (.ord (blockStateEquiv _ B u).val))) fun su =>
      Comp.bind (Comp.emit .arrayRead (index (.ord (blockStateEquiv _ B v).val))) fun sv =>
      Comp.bind (Comp.emit .arrayRead (parts.part su)) fun pu =>
      Comp.bind (Comp.emit .arrayRead (parts.part sv)) fun pv =>
      Comp.bind (readOuterGlobalBlockEdges B rest) fun tail =>
        Comp.emitN .arrayWrite 3 ((pu,pv) :: tail)

@[simp] theorem readOuterGlobalBlockEdges_val (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (readOuterGlobalBlockEdges p index parts B edges).val =
      edges.map (fun e => (outerBlockPart p index parts B ((blockMultigraph _ B).u e),
        outerBlockPart p index parts B ((blockMultigraph _ B).v e))) := by
  induction edges with
  | nil => rfl
  | cons e rest ih => simp only [readOuterGlobalBlockEdges, Comp.bind_val', Comp.emit_val,
      Comp.emitN_val, ih, List.map_cons]; rfl

@[simp] theorem readOuterGlobalBlockEdges_cost (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (readOuterGlobalBlockEdges p index parts B edges).cost = 9*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [readOuterGlobalBlockEdges, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
      Comp.emitN_cost, ih, List.length_cons]
    omega

noncomputable def readOuterGlobalPartEdges (trees : OuterBlockSelections D cert hmst) :
    List (Fin (outerRadialParams D cert hmst).numBlocks) → Comp (List (Fin parts.size × Fin parts.size))
  | [] => Comp.pure []
  | B :: rest =>
      Comp.bind (Comp.emit .arrayRead (p.inputs.aligned B)) fun aligned =>
      Comp.bind (Comp.emit .branch aligned) fun take =>
      Comp.bind (if take then Comp.pure []
        else readOuterGlobalBlockEdges p index parts B (trees B).selected) fun current =>
      Comp.bind (readOuterGlobalPartEdges trees rest) fun tail => appendPartEdgeRecords current tail

@[simp] theorem readOuterGlobalPartEdges_val (trees : OuterBlockSelections D cert hmst)
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (readOuterGlobalPartEdges p index parts trees blocks).val = blocks.flatMap (fun B =>
      if p.inputs.aligned B then [] else (readOuterGlobalBlockEdges p index parts B (trees B).selected).val) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [readOuterGlobalPartEdges, Comp.bind_val', Comp.emit_val, ih,
      appendPartEdgeRecords_val, List.flatMap_cons]
    cases p.inputs.aligned B <;> rfl

structure OuterGlobalTerminals where
  trees : OuterBlockSelections D cert hmst
  edges : List (Fin parts.size × Fin parts.size)
  edges_eq : edges = (readOuterGlobalPartEdges p index parts trees (List.finRange _)).val
  partition : DenseComponentPartition edges
  members : Fin partition.size → List (Fin parts.size)
  members_mem : ∀ g v, v ∈ members g ↔ partition.part v = g

noncomputable def buildOuterGlobalTerminals : Comp (OuterGlobalTerminals p index parts) :=
  Comp.bind (buildOuterBlockSelections D cert hmst) fun trees =>
    let edges := readOuterGlobalPartEdges p index parts trees (List.finRange _)
    let components := buildDenseComponentPartition edges.val
    let members := buildBuckets components.val.part id (List.finRange parts.size)
    { val := {
        trees := trees
        edges := edges.val
        edges_eq := rfl
        partition := components.val
        members := members.val
        members_mem := by intro g v; simp [members, buildBuckets_val] }
      trace := edges.trace ++ components.trace ++ members.trace }

namespace OuterGlobalTerminals
variable {p index parts} (out : OuterGlobalTerminals p index parts)

def stateTerminal (v : Fin n) : Fin out.partition.size := out.partition.part (parts.part v)

theorem same_part {u v : Fin n} (h : parts.part u = parts.part v) :
    out.stateTerminal u = out.stateTerminal v := congrArg out.partition.part h

theorem unaligned_edge (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : p.inputs.aligned B = false)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (he : e ∈ (out.trees B).selected) :
    out.partition.part (outerBlockPart p index parts B ((blockMultigraph _ B).u e)) =
      out.partition.part (outerBlockPart p index parts B ((blockMultigraph _ B).v e)) := by
  apply (out.partition.same_iff _ _).mpr
  apply Relation.EqvGen.rel
  apply List.mem_map.mpr
  refine ⟨(_, _), ?_, rfl⟩
  rw [out.edges_eq, readOuterGlobalPartEdges_val]
  apply List.mem_flatMap.mpr
  refine ⟨B, List.mem_finRange _, ?_⟩
  simp only [hal, Bool.false_eq_true, ite_false, readOuterGlobalBlockEdges_val]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

theorem unaligned_block (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : p.inputs.aligned B = false)
    (u v : Fin (blockMultigraph (outerRadialParams D cert hmst) B).n) :
    out.partition.part (outerBlockPart p index parts B u) =
      out.partition.part (outerBlockPart p index parts B v) := by
  let H := blockMultigraph (outerRadialParams D cert hmst) B
  have hwalk : ∀ {x y : Fin H.n} (walk : H.Walk x y), WalkUsesOnly (out.trees B).tree.edges walk →
      out.partition.part (outerBlockPart p index parts B x) =
        out.partition.part (outerBlockPart p index parts B y) := by
    intro x y walk
    induction walk with
    | nil x => intro _; rfl
    | @cons x y z e hxy rest ih =>
      intro hw
      have he : e ∈ (out.trees B).selected := by
        apply List.mem_toFinset.mp
        rw [(out.trees B).selected_spec]
        exact hw.1
      have hstep := out.unaligned_edge B hal e he
      rcases hxy with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv] at hstep
        exact hstep.trans (ih hw.2)
      · rw [hu, hv] at hstep
        exact hstep.symm.trans (ih hw.2)
  obtain ⟨walk, hw⟩ := (out.trees B).tree.connected u v
  exact hwalk walk hw

end OuterGlobalTerminals
end SSSP.Outer
