import SSSP.Outer.StoredNumericGridView
import SSSP.Outer.StoredOuterPartEdges
import SSSP.Primitives.DenseComponentPartition
import SSSP.Primitives.GroupedConnectivity

/-! Strict-cutoff filtering of the retained actual block-MST selections. The
emitted pairs address the retained augmented state IDs directly. -/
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
  (grid : StoredNumericGridPreparation columns base)

noncomputable def readNumericSelectedPartEdges {B : Fin stars.blocks.size}
    (tree : StoredActualBlockTree stars.source B) (cutoff : ℝ) :
    List (Fin tree.data.graph.m) → Comp (List (Fin prep.special.size×Fin prep.special.size))
  | [] => Comp.pure []
  | e::rest =>
      Comp.bind (Comp.emit .arrayRead e) fun edge =>
      Comp.bind (Comp.emit .arrayRead (tree.data.graph.w edge)) fun weight =>
      Comp.bind (Comp.realLt weight cutoff) fun below =>
      Comp.bind (Comp.emit .branch below) fun keep =>
      Comp.bind (readNumericSelectedPartEdges tree cutoff rest) fun tail =>
        if keep then
          Comp.bind (Comp.emit .arrayRead (tree.data.graph.u edge)) fun u =>
          Comp.bind (Comp.emit .arrayRead (tree.data.graph.v edge)) fun v =>
          Comp.bind (Comp.emit .arrayRead (tree.data.state u)) fun source =>
          Comp.bind (Comp.emit .arrayRead (tree.data.state v)) fun target =>
          Comp.bind (Comp.emitN .arrayWrite 2 (source,target)) fun stored =>
            Comp.emit .arrayWrite (stored::tail)
        else Comp.pure tail

@[simp] theorem readNumericSelectedPartEdges_val {B : Fin stars.blocks.size}
    (tree : StoredActualBlockTree stars.source B) (cutoff : ℝ) (edges : List (Fin tree.data.graph.m)) :
    (readNumericSelectedPartEdges tree cutoff edges).val=
      (edges.filter (fun e =>decide (tree.data.graph.w e<cutoff))).map
        (fun e =>(tree.data.state (tree.data.graph.u e),tree.data.state (tree.data.graph.v e))) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [readNumericSelectedPartEdges,Comp.bind_val',Comp.emit_val,Comp.emitN_val,Comp.realLt,Comp.emit_val,ih]
      by_cases below : tree.data.graph.w e<cutoff <;> simp [below,Comp.bind_val',Comp.emit_val,Comp.emitN_val]

 theorem readNumericSelectedPartEdges_length {B : Fin stars.blocks.size}
    (tree : StoredActualBlockTree stars.source B) (cutoff : ℝ) (edges : List (Fin tree.data.graph.m)) :
    (readNumericSelectedPartEdges tree cutoff edges).val.length≤edges.length := by
  rw [readNumericSelectedPartEdges_val,List.length_map]
  exact List.length_filter_le _ _

 theorem readNumericSelectedPartEdges_cost {B : Fin stars.blocks.size}
    (tree : StoredActualBlockTree stars.source B) (cutoff : ℝ) (edges : List (Fin tree.data.graph.m)) :
    (readNumericSelectedPartEdges tree cutoff edges).cost≤11*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [readNumericSelectedPartEdges,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLt_cost,Comp.realLt,Comp.emit_val]
      split <;> simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,Comp.emitN_val,Comp.pure_cost,List.length_cons] <;> omega

noncomputable def readNumericPartBlockList : List (Fin stars.blocks.size) →
    Comp (List (Fin prep.special.size×Fin prep.special.size))
  | [] => Comp.pure []
  | B::rest =>
      Comp.bind (Comp.emit .arrayRead B) fun block =>
      Comp.bind (Comp.emit .arrayRead (stars.trees block)) fun tree =>
      Comp.bind (Comp.emit .arrayRead tree.selection.selected) fun edges =>
      Comp.bind (Comp.emit .arrayRead (grid.cutoff block)) fun cutoff =>
      Comp.bind (readNumericSelectedPartEdges tree cutoff edges) fun current =>
      Comp.bind (readNumericPartBlockList rest) fun tail =>appendPartEdgeRecords current tail

@[simp] theorem readNumericPartBlockList_val (blocks : List (Fin stars.blocks.size)) :
    (readNumericPartBlockList grid blocks).val=blocks.flatMap (fun B =>
      (readNumericSelectedPartEdges (stars.trees B) (grid.cutoff B) (stars.trees B).selection.selected).val) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
      simp only [readNumericPartBlockList,Comp.bind_val',Comp.emit_val,appendPartEdgeRecords_val,List.flatMap_cons,ih]

 theorem readNumericPartBlockList_length (blocks : List (Fin stars.blocks.size)) :
    (readNumericPartBlockList grid blocks).val.length≤(blocks.map (fun B =>(stars.trees B).selection.selected.length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
      simp only [readNumericPartBlockList,Comp.bind_val',Comp.emit_val,appendPartEdgeRecords_val,List.length_append,List.map_cons,List.sum_cons]
      have hh := readNumericSelectedPartEdges_length (stars.trees B) (grid.cutoff B) (stars.trees B).selection.selected
      omega

 theorem readNumericPartBlockList_cost (blocks : List (Fin stars.blocks.size)) :
    (readNumericPartBlockList grid blocks).cost≤4*blocks.length+
      13*(blocks.map (fun B =>(stars.trees B).selection.selected.length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
      have he := readNumericSelectedPartEdges_cost (stars.trees B) (grid.cutoff B) (stars.trees B).selection.selected
      have hl := readNumericSelectedPartEdges_length (stars.trees B) (grid.cutoff B) (stars.trees B).selection.selected
      simp only [readNumericPartBlockList,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,appendPartEdgeRecords_cost,
        List.length_cons,List.map_cons,List.sum_cons]
      omega

 theorem selectedNumericPartEdges_sum_le :
    (∑B : Fin stars.blocks.size,(stars.trees B).selection.selected.length)≤prep.special.size := by
  have hn := storedActualBlockTrees_vertices_sum_le stars.source stars.trees
  calc
    _ ≤ ∑B : Fin stars.blocks.size,(stars.trees B).embedded.graph.n := by
      apply Finset.sum_le_sum
      intro B _
      have hc := (stars.trees B).selection.tree.card_edges (stars.source.nonempty (stars.trees B).data)
      have hl : (stars.trees B).selection.selected.length=(stars.trees B).selection.tree.edges.card := by
        rw [←(stars.trees B).selection.selected_spec,List.toFinset_card_of_nodup (stars.trees B).selection.selected_nodup]
      change (stars.trees B).selection.selected.length≤(stars.trees B).data.graph.n
      omega
    _ ≤ _ := hn

noncomputable def buildStoredNumericPartEdges : Comp (List (Fin prep.special.size×Fin prep.special.size)) :=
  readNumericPartBlockList grid (List.finRange stars.blocks.size)

 theorem buildStoredNumericPartEdges_length : (buildStoredNumericPartEdges grid).val.length≤prep.special.size := by
  have hh := readNumericPartBlockList_length grid (List.finRange stars.blocks.size)
  rw [←List.ofFn_eq_map,List.sum_ofFn] at hh
  exact hh.trans (selectedNumericPartEdges_sum_le (stars:=stars))

 theorem buildStoredNumericPartEdges_cost : (buildStoredNumericPartEdges grid).cost≤17*prep.special.size := by
  have hh := readNumericPartBlockList_cost grid (List.finRange stars.blocks.size)
  rw [List.length_finRange,←List.ofFn_eq_map,List.sum_ofFn] at hh
  have hs := selectedNumericPartEdges_sum_le (stars:=stars)
  have hb := stars.blocks.size_le
  change (readNumericPartBlockList grid (List.finRange stars.blocks.size)).cost≤_
  omega

 theorem numericPartEdge_preserves_block {u v : Fin prep.special.size}
    (h : (u,v)∈(buildStoredNumericPartEdges grid).val) :
    stars.blocks.stateBlock u=stars.blocks.stateBlock v := by
  rw [buildStoredNumericPartEdges,readNumericPartBlockList_val,List.mem_flatMap] at h
  obtain ⟨B,hB,he⟩ := h
  rw [readNumericSelectedPartEdges_val,List.mem_map] at he
  obtain ⟨e,he,hpair⟩ := he
  have hu := congrArg Prod.fst hpair
  have hv := congrArg Prod.snd hpair
  change (stars.trees B).data.state ((stars.trees B).data.graph.u e)=u at hu
  change (stars.trees B).data.state ((stars.trees B).data.graph.v e)=v at hv
  have hs : stars.blocks.stateBlock u=B := by
    rw [←hu,←stars.source.part_eq,(stars.trees B).data.state_part]
  have ht : stars.blocks.stateBlock v=B := by
    rw [←hv,←stars.source.part_eq,(stars.trees B).data.state_part]
  exact hs.trans ht.symm

 theorem numericPartUnion_preserves_block {u v : Fin prep.special.size}
    (h : ufEquiv ((buildStoredNumericPartEdges grid).val.map (fun p =>UFOp.union p.1 p.2)) u v) :
    stars.blocks.stateBlock u=stars.blocks.stateBlock v := by
  apply eqvGen_preserves_group stars.blocks.stateBlock (fun a b he => ?_) h
  obtain ⟨pair,hpair,heq⟩ := List.mem_map.mp he
  rcases pair with ⟨x,y⟩
  obtain ⟨rfl,rfl⟩ := UFOp.union.inj heq
  exact numericPartEdge_preserves_block grid hpair

noncomputable def buildStoredNumericPartComponents :
    Comp (DenseComponentPartition (buildStoredNumericPartEdges grid).val) :=
  let edges := buildStoredNumericPartEdges grid
  let components := buildDenseComponentPartition edges.val
  ⟨components.val,edges.trace++components.trace⟩

 theorem buildStoredNumericPartComponents_cost :
    ((buildStoredNumericPartComponents grid).cost : ℝ)≤210*(prep.special.size : ℝ)*tau prep.special.size := by
  have he := buildStoredNumericPartEdges_cost grid
  have hl := buildStoredNumericPartEdges_length grid
  have hn : 1≤prep.special.size := by
    have hh := (prep.special.index (.ord ((outerRadialParams D cert hmst).inNativeState ⟨0,G.n_pos⟩))).isLt
    change _<prep.special.size at hh
    omega
  have hc := buildDenseComponentPartition_cost hn (buildStoredNumericPartEdges grid).val
  have heR : ((buildStoredNumericPartEdges grid).cost : ℝ)≤17*(prep.special.size : ℝ) := by exact_mod_cast he
  have hlR : ((buildStoredNumericPartEdges grid).val.length : ℝ)≤prep.special.size := by exact_mod_cast hl
  have ht := tau_ge_two prep.special.size
  have hn0 : (0:ℝ)≤prep.special.size := Nat.cast_nonneg _
  have total : (buildStoredNumericPartComponents grid).cost=(buildStoredNumericPartEdges grid).cost+
      (buildDenseComponentPartition (buildStoredNumericPartEdges grid).val).cost := by exact List.length_append
  rw [total,Nat.cast_add]
  change ((buildStoredNumericPartEdges grid).cost : ℝ)+
    ((buildDenseComponentPartition (buildStoredNumericPartEdges grid).val).cost : ℝ)≤_
  nlinarith
end SSSP.Outer
