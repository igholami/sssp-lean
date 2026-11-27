import SSSP.Local.RuntimeTinyMiddleHeightBounds
import SSSP.Local.RuntimeGlobalParentActivation
import SSSP.Local.RuntimeLocalGlobalLeaves
import SSSP.Primitives.ForestExpansionHeightOrder

/-! Correct copied height order of the final implemented local graft. Both
aligned and unaligned attachment inequalities come from actual event streams. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} {inner : RuntimeLocalInnerData p prelude hlarge}
    {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}
namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)

 theorem attachment_height_strict (hmst : T.IsMST)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (r : Fin inner.joined.expansion.result.size)
    (parent : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+global.forest.records.length))
    (hp : global.forest.index.forest.parent (out.expansion.labels.owner r)=some parent) :
    inner.joined.expansion.result.height r<global.forest.index.height parent := by
  obtain ⟨s,hs⟩ := inner.terminal_descendant r
  have hs' : inner.joined.expansion.result.forest.IsAncestor r (out.leaves.val s) := by
    rw [out.leaves.property s];exact hs
  have he := out.expansion.labels.descendant r s hs'
  rw [he,out.attachment_eq s,inner.global.property s] at hp
  cases hc : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID with
  | some i =>
    have hi := inner.joined.height_lt_aligned_cutoff inner.presence r s hs i hc
    have hg := runtimeGlobal_alignedParent_ge_cutoff p prelude inner.tiny.source inner.representative packing
      hmst hlarge cuts hcuts global originals _ i hc s rfl parent hp
    exact hi.trans_le hg
  | none =>
    obtain ⟨record,name,key,hname⟩ := runtimeGlobal_unalignedParent_named p prelude inner.tiny.source
      inner.representative packing hmst hlarge cuts hcuts global originals s hc parent hp
    have hi := inner.joined.height_lt_unaligned_halfName inner.presence hmst r s hs hc record name key hname
    have hg := runtimeGlobal_unalignedParent_ge_halfName p prelude inner.tiny.source inner.representative packing
      hmst hlarge cuts hcuts global originals s hc record name key hname parent hp
    exact hi.trans_le hg

 theorem raw_height_parent (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (u parent : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+
      global.forest.records.length+inner.joined.expansion.result.size))
    (hp : out.expansion.forest.parent u=some parent) : out.expansion.height u≤out.expansion.height parent := by
  rw [out.expansion.forest_eq] at hp
  rw [out.expansion.height_eq]
  exact buildExpansionHeights_parent_monotone global.forest.index.forest inner.joined.expansion.result.forest
    out.expansion.labels.owner inner.joined.expansion.result.height global.forest.index.height
    (fun v parent hp =>(out.expansion.labels.parent v parent hp).symm)
    (RuntimeLocalGlobalExpansion.root_owner_injective inner packing global out)
    (fun r q _ =>RuntimeLocalGlobalExpansion.attachment_leaf inner packing global out r q)
    global.height_parent (fun v parent hp =>(inner.joined.height_parent_strict inner.presence lower v parent hp).le)
    (fun r parent _ hp =>(out.attachment_height_strict hmst cuts hcuts originals r parent hp).le) u parent hp

 theorem raw_parent_positive
    (u parent : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+
      global.forest.records.length+inner.joined.expansion.result.size))
    (hp : out.expansion.forest.parent u=some parent) : 0<out.expansion.height parent := by
  rw [out.expansion.forest_eq] at hp
  rw [out.expansion.height_eq]
  exact buildExpansionHeights_parent_positive global.forest.index.forest inner.joined.expansion.result.forest
    out.expansion.labels.owner inner.joined.expansion.result.height global.forest.index.height
    (fun v parent hp =>(out.expansion.labels.parent v parent hp).symm)
    (RuntimeLocalGlobalExpansion.root_owner_injective inner packing global out)
    (fun r q _ =>RuntimeLocalGlobalExpansion.attachment_leaf inner packing global out r q)
    global.parent_positive inner.joined.parent_positive u parent hp

 theorem raw_terminal_zero (s : Fin computed.prepared.packing.arrays.inverse.size) :
    out.expansion.height (out.expansion.leaf s)=0 := by
  rw [out.expansion.leaf_eq,out.expansion.height_eq,
    buildExpansionHeights_local inner.joined.expansion.result.forest out.expansion.labels.owner inner.joined.expansion.result.height
      (RuntimeLocalGlobalExpansion.root_owner_injective inner packing global out),out.leaves.property s]
  exact inner.joined.terminal_height_zero s

 theorem height_parent_strict (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (u parent : Fin out.expansion.result.size) (hp : out.expansion.result.forest.parent u=some parent) :
    out.expansion.result.height u<out.expansion.result.height parent :=
  out.expansion.result.flattened_height_parent_lt (out.raw_height_parent hmst lower cuts hcuts originals)
    out.raw_terminal_zero out.raw_parent_positive u parent hp

 theorem parent_positive (u parent : Fin out.expansion.result.size)
    (hp : out.expansion.result.forest.parent u=some parent) : 0<out.expansion.result.height parent :=
  out.expansion.result.parent_height_positive (out.expansion.flattened.parent_height_positive out.raw_parent_positive) u parent hp

 theorem terminal_height_zero (s : Fin computed.prepared.packing.arrays.inverse.size) :
    out.expansion.result.height (out.expansion.result.terminalLeaf s)=0 := by
  rw [out.expansion.result.height_eq,out.expansion.result.packing.embed_terminalLeaf]
  exact out.raw_terminal_zero s

 theorem internal_height_positive (u : Fin out.expansion.result.size)
    (hn : ∀s,out.expansion.result.terminalLeaf s≠u) : 0<out.expansion.result.height u := by
  obtain ⟨s,t,hlca⟩ := out.expansion.result.nonterminal_lca_witness u hn
  have hs := (out.expansion.result.forest.lca_is_common_ancestor hlca).1
  obtain ⟨child,hparent,_⟩ := TerminalForestPruning.descendant_child out.expansion.result.forest u
    (out.expansion.result.terminalLeaf s) hs (hn s)
  exact out.parent_positive child u hparent

end RuntimeLocalGlobalExpansion
end SSSP.Local
