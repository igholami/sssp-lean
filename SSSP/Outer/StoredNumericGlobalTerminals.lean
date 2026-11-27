import SSSP.Outer.StoredNumericPartData
import SSSP.Primitives.BucketConstruction

/-! Unaligned-block contraction over actual augmented block IDs and retained
MST edge lists. State and part lookups address computed arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (grid : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData grid)

noncomputable def readNumericGlobalBlockEdges {B : Fin stars.blocks.size}
    (tree : StoredActualBlockTree stars.source B) :
    List (Fin tree.data.graph.m) → Comp (List (Fin parts.components.size×Fin parts.components.size))
  | [] => Comp.pure []
  | e::rest =>
    Comp.bind (Comp.emit .arrayRead e) fun edge =>
    Comp.bind (Comp.emit .arrayRead (tree.data.graph.u edge)) fun u =>
    Comp.bind (Comp.emit .arrayRead (tree.data.graph.v edge)) fun v =>
    Comp.bind (Comp.emit .arrayRead (tree.data.state u)) fun su =>
    Comp.bind (Comp.emit .arrayRead (tree.data.state v)) fun sv =>
    Comp.bind (Comp.emit .arrayRead (parts.components.part su)) fun pu =>
    Comp.bind (Comp.emit .arrayRead (parts.components.part sv)) fun pv =>
    Comp.bind (readNumericGlobalBlockEdges tree rest) fun tail =>
      Comp.emitN .arrayWrite 3 ((pu,pv)::tail)

@[simp] theorem readNumericGlobalBlockEdges_val {B : Fin stars.blocks.size}
    (tree : StoredActualBlockTree stars.source B) (edges : List (Fin tree.data.graph.m)) :
    (readNumericGlobalBlockEdges grid parts tree edges).val=edges.map (fun e =>
      (parts.components.part (tree.data.state (tree.data.graph.u e)),
        parts.components.part (tree.data.state (tree.data.graph.v e)))) := by
  induction edges with
  | nil => rfl
  | cons e rest ih => simp only [readNumericGlobalBlockEdges,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,List.map_cons]

@[simp] theorem readNumericGlobalBlockEdges_cost {B : Fin stars.blocks.size}
    (tree : StoredActualBlockTree stars.source B) (edges : List (Fin tree.data.graph.m)) :
    (readNumericGlobalBlockEdges grid parts tree edges).cost=10*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [readNumericGlobalBlockEdges,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,ih,List.length_cons]
    omega

noncomputable def readNumericGlobalPartEdges : List (Fin stars.blocks.size) →
    Comp (List (Fin parts.components.size×Fin parts.components.size))
  | [] => Comp.pure []
  | B::rest =>
    Comp.bind (Comp.emit .arrayRead B) fun block =>
    Comp.bind (Comp.emit .arrayRead (grid.alignment.alignment.aligned block)) fun aligned =>
    Comp.bind (Comp.emit .branch aligned) fun take =>
    Comp.bind (if take then Comp.pure [] else
      Comp.bind (Comp.emit .arrayRead (stars.trees block)) fun tree =>
      Comp.bind (Comp.emit .arrayRead tree.selection.selected) fun edges =>
        readNumericGlobalBlockEdges grid parts tree edges) fun current =>
    Comp.bind (readNumericGlobalPartEdges rest) fun tail => appendPartEdgeRecords current tail

@[simp] theorem readNumericGlobalPartEdges_val (blocks : List (Fin stars.blocks.size)) :
    (readNumericGlobalPartEdges grid parts blocks).val=blocks.flatMap (fun B =>
      if grid.alignment.alignment.aligned B then [] else
        (readNumericGlobalBlockEdges grid parts (stars.trees B) (stars.trees B).selection.selected).val) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [readNumericGlobalPartEdges,Comp.bind_val',Comp.emit_val,ih,appendPartEdgeRecords_val,List.flatMap_cons]
    cases grid.alignment.alignment.aligned B <;> simp only [Bool.false_eq_true,ite_false,ite_true,Comp.bind_val',Comp.emit_val,Comp.pure_val]

 theorem readNumericGlobalPartEdges_cost (blocks : List (Fin stars.blocks.size)) :
    (readNumericGlobalPartEdges grid parts blocks).cost≤
      5*blocks.length+30*(blocks.map (fun B =>(stars.trees B).selection.selected.length)).sum := by
  induction blocks with
  | nil => simp only [readNumericGlobalPartEdges,Comp.pure_cost,List.length_nil,List.map_nil,List.sum_nil];omega
  | cons B rest ih =>
    have hlen : ∀{B : Fin stars.blocks.size} (tree : StoredActualBlockTree stars.source B),
        (readNumericGlobalBlockEdges grid parts tree tree.selection.selected).val.length=tree.selection.selected.length := by
      intro B tree
      rw [readNumericGlobalBlockEdges_val,List.length_map]
    simp only [readNumericGlobalPartEdges,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    split <;> simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost,Comp.pure_val,Comp.bind_val',
      appendPartEdgeRecords_cost,readNumericGlobalBlockEdges_cost,hlen,List.length_nil,
      List.length_cons,List.map_cons,List.sum_cons] <;> omega

structure StoredNumericGlobalTerminals where
  edges : List (Fin parts.components.size×Fin parts.components.size)
  edges_eq : edges=(readNumericGlobalPartEdges grid parts (List.finRange stars.blocks.size)).val
  partition : DenseComponentPartition edges
  members : Fin partition.size→List (Fin parts.components.size)
  members_mem : ∀g v,v∈members g ↔ partition.part v=g

noncomputable def buildStoredNumericGlobalTerminals : Comp (StoredNumericGlobalTerminals grid parts) := by
  let edges := readNumericGlobalPartEdges grid parts (List.finRange stars.blocks.size)
  let components := buildDenseComponentPartition edges.val
  let members := buildBuckets components.val.part id (List.finRange parts.components.size)
  exact {
    val := {
      edges := edges.val
      edges_eq := rfl
      partition := components.val
      members := members.val
      members_mem := by intro g v; simp [members,buildBuckets_val] }
    trace := edges.trace++components.trace++members.trace }

namespace StoredNumericGlobalTerminals
variable {grid parts} (out : StoredNumericGlobalTerminals grid parts)

def stateTerminal (v : Fin prep.special.size) : Fin out.partition.size :=
  out.partition.part (parts.components.part v)

theorem unaligned_selected_edge (B : Fin stars.blocks.size)
    (hal : grid.alignment.alignment.aligned B=false)
    (e : Fin (stars.trees B).data.graph.m) (he : e∈(stars.trees B).selection.selected) :
    out.stateTerminal ((stars.trees B).data.state ((stars.trees B).data.graph.u e))=
      out.stateTerminal ((stars.trees B).data.state ((stars.trees B).data.graph.v e)) := by
  apply (out.partition.same_iff _ _).mpr
  apply Relation.EqvGen.rel
  apply List.mem_map.mpr
  refine ⟨(parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.u e)),
    parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.v e))),?_,rfl⟩
  rw [out.edges_eq,readNumericGlobalPartEdges_val,List.mem_flatMap]
  refine ⟨B,List.mem_finRange _,?_⟩
  simp only [hal,Bool.false_eq_true,ite_false,readNumericGlobalBlockEdges_val]
  exact List.mem_map.mpr ⟨e,he,rfl⟩

theorem unaligned_block (B : Fin stars.blocks.size)
    (hal : grid.alignment.alignment.aligned B=false)
    (u v : Fin (stars.trees B).data.graph.n) :
    out.stateTerminal ((stars.trees B).data.state u)=out.stateTerminal ((stars.trees B).data.state v) := by
  let tree := stars.trees B
  have lift : ∀{a c : Fin tree.data.graph.n} (walk : tree.data.graph.Walk a c),
      WalkUsesOnly tree.selection.tree.edges walk →
      out.stateTerminal (tree.data.state a)=out.stateTerminal (tree.data.state c) := by
    intro a c walk
    induction walk with
    | nil => intro _;rfl
    | @cons x y z e hxy rest ih =>
      intro hw
      have he : e∈tree.selection.selected := by
        rw [←List.mem_toFinset,tree.selection.selected_spec]
        exact hw.1
      have step := out.unaligned_selected_edge B hal e he
      rcases hxy with ⟨hu,hv⟩|⟨hu,hv⟩
      · rw [hu,hv] at step
        exact step.trans (ih hw.2)
      · rw [hu,hv] at step
        exact step.symm.trans (ih hw.2)
  obtain ⟨walk,hw⟩ := tree.selection.tree.connected u v
  exact lift walk hw
end StoredNumericGlobalTerminals

end SSSP.Outer
