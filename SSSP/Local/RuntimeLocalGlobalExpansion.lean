import SSSP.Local.RuntimeLocalInnerPipeline
import SSSP.Local.RuntimeGlobalJoinEvents
import SSSP.Local.ClassedJoinForestLeaves

/-! Actual final graft of the complete tiny/middle forest into the global
integer-class forest. Attachment labels are materialized through the returned
global terminal table; their consistency is proved from the inner algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n}
    (inner : RuntimeLocalInnerData p prelude hlarge)
    (packing : PackedVertexData data.pivotVertices) (global : RuntimeGlobalJoinForest p packing)

noncomputable def copyRuntimeGlobalAttachment (v : Fin computed.prepared.packing.arrays.inverse.size) :=
  Comp.bind (Comp.emit .arrayRead (inner.global.val v)) fun terminal =>
    Comp.bind (Comp.emit .arrayRead (global.forest.index.leaf (Fin.castAdd packing.inverse.size terminal))) fun leaf =>
      Comp.emit .arrayWrite leaf

@[simp] theorem copyRuntimeGlobalAttachment_val (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (copyRuntimeGlobalAttachment inner packing global v).val=
      global.forest.index.leaf (Fin.castAdd packing.inverse.size (inner.global.val v)) := rfl

@[simp] theorem copyRuntimeGlobalAttachment_cost (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (copyRuntimeGlobalAttachment inner packing global v).cost=3 := by
  simp only [copyRuntimeGlobalAttachment,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]

noncomputable def buildRuntimeGlobalAttachments := buildDependentTable (copyRuntimeGlobalAttachment inner packing global)

@[simp] theorem buildRuntimeGlobalAttachments_val (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (buildRuntimeGlobalAttachments inner packing global).val v=
      global.forest.index.leaf (Fin.castAdd packing.inverse.size (inner.global.val v)) := by
  rw [buildRuntimeGlobalAttachments,buildDependentTable_val,copyRuntimeGlobalAttachment_val]

 theorem buildRuntimeGlobalAttachments_cost :
    (buildRuntimeGlobalAttachments inner packing global).cost=5*computed.prepared.packing.arrays.inverse.size := by
  rw [buildRuntimeGlobalAttachments,buildDependentTable_cost]
  simp only [copyRuntimeGlobalAttachment_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega

structure RuntimeLocalGlobalExpansion where
  leaves : {leaves : Fin computed.prepared.packing.arrays.inverse.size→Fin inner.joined.expansion.result.size //
    ∀v,leaves v=inner.joined.expansion.result.terminalLeaf v}
  attachment : Fin computed.prepared.packing.arrays.inverse.size→
    Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+global.forest.records.length)
  attachment_eq : ∀v,attachment v=global.forest.index.leaf (Fin.castAdd packing.inverse.size (inner.global.val v))
  expansion : TerminalForestExpansion global.forest.index.forest inner.joined.expansion.result.forest
    global.forest.index.height inner.joined.expansion.result.height leaves.val attachment

noncomputable def buildRuntimeLocalGlobalExpansion : Comp (RuntimeLocalGlobalExpansion inner packing global) := by
  let leaves := TerminalForestPruning.buildStoredTerminalLeaves inner.joined.expansion.result
  let attachment := buildRuntimeGlobalAttachments inner packing global
  have consistent : ∀u v,inner.joined.expansion.result.forest.rootOf (leaves.val.val u)=
      inner.joined.expansion.result.forest.rootOf (leaves.val.val v) →attachment.val u=attachment.val v := by
    intro u v he
    rw [leaves.val.property u,leaves.val.property v] at he
    rw [buildRuntimeGlobalAttachments_val,buildRuntimeGlobalAttachments_val,(inner.root_iff u v).mp he]
  have complete : ∀u,∃v,inner.joined.expansion.result.forest.IsAncestor u (leaves.val.val v) := by
    intro u
    obtain ⟨v,hv⟩ := inner.terminal_descendant u
    exact ⟨v,by rw [leaves.val.property v];exact hv⟩
  let expanded := buildTerminalForestExpansion global.forest.index.forest inner.joined.expansion.result.forest
    global.forest.index.height inner.joined.expansion.result.height leaves.val.val attachment.val consistent complete
  exact ⟨⟨leaves.val,attachment.val,buildRuntimeGlobalAttachments_val inner packing global,expanded.val⟩,
    leaves.trace++attachment.trace++expanded.trace⟩

attribute [local irreducible] buildTerminalForestExpansion buildRuntimeGlobalAttachments

 theorem buildRuntimeLocalGlobalExpansion_cost :
    (buildRuntimeLocalGlobalExpansion inner packing global).cost≤
      192*(computed.prepared.packing.arrays.inverse.size+packing.inverse.size+global.forest.records.length)+
        485*computed.prepared.packing.arrays.inverse.size+6 := by
  let leaves := TerminalForestPruning.buildStoredTerminalLeaves inner.joined.expansion.result
  let attachment := buildRuntimeGlobalAttachments inner packing global
  have consistent : ∀u v,inner.joined.expansion.result.forest.rootOf (leaves.val.val u)=
      inner.joined.expansion.result.forest.rootOf (leaves.val.val v) →attachment.val u=attachment.val v := by
    intro u v he
    rw [leaves.val.property u,leaves.val.property v] at he
    rw [buildRuntimeGlobalAttachments_val,buildRuntimeGlobalAttachments_val,(inner.root_iff u v).mp he]
  have complete : ∀u,∃v,inner.joined.expansion.result.forest.IsAncestor u (leaves.val.val v) := by
    intro u
    obtain ⟨v,hv⟩ := inner.terminal_descendant u
    exact ⟨v,by rw [leaves.val.property v];exact hv⟩
  let expanded := buildTerminalForestExpansion global.forest.index.forest inner.joined.expansion.result.forest
    global.forest.index.height inner.joined.expansion.result.height leaves.val.val attachment.val consistent complete
  have hl := TerminalForestPruning.buildStoredTerminalLeaves_cost inner.joined.expansion.result
  have ha := buildRuntimeGlobalAttachments_cost inner packing global
  have he := buildTerminalForestExpansion_cost global.forest.index.forest inner.joined.expansion.result.forest
    global.forest.index.height inner.joined.expansion.result.height leaves.val.val attachment.val consistent complete
  have hs := inner.size_le
  change leaves.cost=_ at hl
  change attachment.cost=_ at ha
  change expanded.cost≤_ at he
  change inner.joined.expansion.result.packing.size≤_ at hs
  unfold buildRuntimeLocalGlobalExpansion
  simp only [Comp.cost,List.length_append]
  change leaves.cost+attachment.cost+expanded.cost≤_
  omega

namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)

 theorem root_owner_injective :
    ∀u v,inner.joined.expansion.result.forest.parent u=none →
      inner.joined.expansion.result.forest.parent v=none →
      out.expansion.labels.owner u=out.expansion.labels.owner v →u=v := by
  apply ForestComponentLabels.roots_injective inner.joined.expansion.result.forest out.leaves.val out.attachment
    out.expansion.labels
  · intro u
    obtain ⟨v,hv⟩ := inner.terminal_descendant u
    exact ⟨v,by rw [out.leaves.property v];exact hv⟩
  · intro u v he
    rw [out.attachment_eq u,out.attachment_eq v] at he
    have hi : Function.Injective global.forest.index.leaf := global.leaf_injective
    have hglobal : inner.global.val u=inner.global.val v := by
      have hh := hi he
      exact Fin.ext (congrArg (fun x : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size) =>x.val) hh)
    rw [out.leaves.property u,out.leaves.property v]
    exact (inner.root_iff u v).mpr hglobal

 theorem attachment_leaf (u : Fin inner.joined.expansion.result.size) :
    ∀v,global.forest.index.forest.parent v≠some (out.expansion.labels.owner u) := by
  obtain ⟨s,hs⟩ := inner.terminal_descendant u
  have he := out.expansion.labels.descendant u s (by rw [out.leaves.property s];exact hs)
  rw [he,out.attachment_eq s]
  exact global.leaf_is_leaf _


end RuntimeLocalGlobalExpansion
end SSSP.Local
