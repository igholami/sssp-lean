import SSSP.Local.StoredLocalRadialCache
import SSSP.Local.StoredBlockScale
import SSSP.Local.ComputedRuntimeThresholds
import SSSP.Local.RuntimeBaseWitnessCost
import SSSP.Local.RuntimeStateAttachmentNames
import SSSP.Local.NamedSupportCatalogue
import SSSP.Local.StoredNamedSupportFrameGrid

/-! Complete retained-input source pipeline for global named supports: actual
B₀/θ pointers, LCA names, block scales, median alignment, positive support
endpoints, dense support storage, and shared grid/window construction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

structure RuntimeNamedSupportPrelude (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)) where
  index : StoredOwnerBottleneck data.decomp 1
  base : RuntimeBaseWitnesses (localRadialParams G T data.decomp) computed.prepared
  attachments : RuntimeAttachmentWitnesses (localRadialParams G T data.decomp) computed.prepared base
  blockNames : Fin computed.prepared.partition.size →Option
    (NamedAttachmentRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m index.size)
  blockNames_eq : ∀B,blockNames B=(nameRuntimeAttachment index attachments.names B).val
  stateNames : RuntimeStateAttachmentNames attachments index
  scales : ∀B : Fin computed.prepared.partition.size,
    {scale : ℝ //scale=blockScale G T data.decomp (computed.prepared.partition.canonicalEquiv B)}
  alignment : ComputedBlockAlignment G.n blockNames index.index.height (fun B =>(scales B).val)
  supports : List (NamedSupportRow G.n blockNames index.index.height (fun B =>(scales B).val) alignment)
  support_names : supports.map NamedSupportRow.name=(List.finRange index.size).filter
    (fun name =>decide (0 < index.index.height name))
  catalogue : NamedSupportCatalogue supports
  grid : StoredNamedSupportFrameGrid catalogue.supports (26*L G.n)

noncomputable def buildRuntimeNamedSupportPrelude {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (cache : StoredRadialTableCache (localRadialParams G T data.decomp))
    (computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)) :
    Comp (RuntimeNamedSupportPrelude G T data computed) := by
  let P:=localRadialParams G T data.decomp
  let index:=buildOwnerStoredBottleneck data howner hpivots 1
  let base:=buildRuntimeBaseWitnesses P cache.tables computed.prepared
  let attachments:=buildRuntimeAttachmentWitnesses P computed.prepared computed.values base.val
  let blockNames:=buildNamedAttachmentTable index.val attachments.val.names
  let stateNames:=buildRuntimeStateAttachmentNames attachments.val index.val
  let scales:=buildStoredBlockScales G T data.decomp computed.prepared cache.tables cache.shells cache.capacity
  let scaleValues:=fun B =>(scales.val B).val
  let alignment:=computeBlockAlignment G.n blockNames.val.val index.val.index.height scaleValues
  let supports:=collectNamedSupports G.n G.n_pos blockNames.val.val index.val.index.height scaleValues alignment.val
    (List.finRange index.val.size)
  have hn : (supports.val.map NamedSupportRow.name).Nodup :=by
    change ((collectNamedSupports G.n G.n_pos blockNames.val.val index.val.index.height scaleValues alignment.val
      (List.finRange index.val.size)).val.map NamedSupportRow.name).Nodup
    rw [collectNamedSupports_names]
    exact (List.nodup_finRange _).filter _
  let catalogue:=buildNamedSupportCatalogue supports.val hn
  let grid:=buildStoredNamedSupportFrameGrid catalogue.val.supports (26*L G.n) catalogue.val.positive catalogue.val.width
  exact {
    val := {
      index:=index.val
      base:=base.val
      attachments:=attachments.val
      blockNames:=blockNames.val.val
      blockNames_eq:=blockNames.val.property
      stateNames:=stateNames.val
      scales:=scales.val
      alignment:=alignment.val
      supports:=supports.val
      support_names:=collectNamedSupports_names G.n G.n_pos blockNames.val.val index.val.index.height scaleValues alignment.val _
      catalogue:=catalogue.val
      grid:=grid.val }
    trace:=index.trace++base.trace++attachments.trace++blockNames.trace++stateNames.trace++scales.trace++
      alignment.trace++supports.trace++catalogue.trace++grid.trace }

structure StoredLocalNamedSupportResult (G : PosGraph) (T : SpanningTree G.toMultigraph) where
  radial : StoredLocalRadialCacheResult G T
  computed : ComputedRuntimeThresholds (localRadialParams G T radial.owners.decomp)
  supportData : RuntimeNamedSupportPrelude G T radial.owners computed

/-- Actual default source construction. It takes no support, alignment, name,
macro, shell, θ, or attaining-record table as an external numeric input. -/
noncomputable def buildStoredLocalNamedSupports (G : PosGraph) (T : SpanningTree G.toMultigraph) :
    Comp (StoredLocalNamedSupportResult G T) := by
  have hb : 1 ≤ localB G.n :=one_le_pow₀ (L_ge_one G.n)
  let radial:=buildStoredLocalRadialCache G T
  let computed:=computePreparedRuntimeThresholds (localRadialParams G T radial.val.owners.decomp) radial.val.cache.tables
  have ho : ∀v,radial.val.owners.assignment.owner v=radial.val.owners.decomp.owner v :=
    constructedOwner_owner_eq (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  have hp : ∀v,v∈radial.val.owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) :=
    constructedOwner_pivots (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb
  let supportData:=buildRuntimeNamedSupportPrelude radial.val.owners ho hp radial.val.cache computed.val
  exact {
    val := ⟨radial.val,computed.val,supportData.val⟩
    trace := radial.trace++computed.trace++supportData.trace }

end SSSP.Local
