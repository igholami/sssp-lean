import SSSP.Local.RuntimeNamedSupportPrelude
import SSSP.Local.StoredPivotBottleneckCost

/-! Cost of the executed naming/support prelude, before the local pivot-count
inequality absorbs the catalogue and grid work. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
  (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (cache : StoredRadialTableCache (localRadialParams G T data.decomp))
  (computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp))

theorem buildRuntimeNamedSupportPrelude_cost :
    let index := buildOwnerStoredBottleneck data howner hpivots 1
    let output := buildRuntimeNamedSupportPrelude data howner hpivots cache computed
    output.cost ≤ index.cost+10*G.n+98*(reducedGraph G T).m+
      (20*treeQueryOverhead+1193)*computed.prepared.partition.size+
      (20*treeQueryOverhead+137)*computed.prepared.packing.arrays.inverse.size+
      52*computed.prepared.arcs.length+7+
      ((Nat.log 2 computed.prepared.partition.size+1)*(100*(Nat.log 2 G.n+1)+73)+
        11+160*(Nat.log 2 G.n+1)+126+3*Nat.clog 2 (index.val.size+2)+61+5*(26*L G.n+1)+
        64*(Nat.clog 2 (output.val.grid.grid.len+2)+1))*index.val.size := by
  let P := localRadialParams G T data.decomp
  let index := buildOwnerStoredBottleneck data howner hpivots 1
  let base := buildRuntimeBaseWitnesses P cache.tables computed.prepared
  let attachments := buildRuntimeAttachmentWitnesses P computed.prepared computed.values base.val
  let blockNames := buildNamedAttachmentTable index.val attachments.val.names
  let stateNames := buildRuntimeStateAttachmentNames attachments.val index.val
  let scales := buildStoredBlockScales G T data.decomp computed.prepared cache.tables cache.shells cache.capacity
  let scaleValues := fun B =>(scales.val B).val
  let alignment := computeBlockAlignment G.n blockNames.val.val index.val.index.height scaleValues
  let supports := collectNamedSupports G.n G.n_pos blockNames.val.val index.val.index.height scaleValues alignment.val
    (List.finRange index.val.size)
  have hn : (supports.val.map NamedSupportRow.name).Nodup := by
    rw [collectNamedSupports_names]
    exact (List.nodup_finRange _).filter _
  let catalogue := buildNamedSupportCatalogue supports.val hn
  let grid := buildStoredNamedSupportFrameGrid catalogue.val.supports (26*L G.n) catalogue.val.positive catalogue.val.width
  have hbase := buildRuntimeBaseWitnesses_cost P cache.tables computed.prepared
  have hatt := buildRuntimeAttachmentWitnesses_cost P computed.prepared computed.values base.val
  have hnames := buildNamedAttachmentTable_cost index.val attachments.val.names
  have hstates := buildRuntimeStateAttachmentNames_cost attachments.val index.val
  have hscales := buildStoredBlockScales_cost G T data.decomp computed.prepared cache.tables cache.shells cache.capacity
  have halign := computeBlockAlignment_cost G.n blockNames.val.val index.val.index.height scaleValues
  have hsupp := collectNamedSupports_cost G.n G.n_pos blockNames.val.val index.val.index.height scaleValues alignment.val
    (List.finRange index.val.size)
  have hflags := alignment.val.size
  simp only [List.length_finRange] at hsupp
  have hlen : supports.val.length≤ index.val.size := by
    have h := congrArg List.length (collectNamedSupports_names G.n G.n_pos blockNames.val.val
      index.val.index.height scaleValues alignment.val (List.finRange index.val.size))
    simp only [List.length_map] at h
    exact h.trans_le ((List.length_filter_le _ _).trans_eq (by simp only [List.length_finRange]))
  have hcat := buildNamedSupportCatalogue_cost supports.val hn
  have hgrid := buildStoredNamedSupportFrameGrid_cost catalogue.val.supports (26*L G.n) catalogue.val.positive catalogue.val.width
  have hsize : catalogue.val.supports.size=supports.val.length := catalogue.val.support_size
  conv at hgrid => rhs;rw [hsize]
  have hclog := Nat.clog_mono_right 2 (show supports.val.length+2≤ index.val.size+2 by omega)
  have hsort := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hclog) hlen
  have hgridlen : grid.val.grid.len=(buildRuntimeNamedSupportPrelude data howner hpivots cache computed).val.grid.grid.len := rfl
  change base.cost≤ _ at hbase
  change attachments.cost≤ _ at hatt
  change blockNames.cost≤ _ at hnames
  change stateNames.cost≤ _ at hstates
  change scales.cost=_ at hscales
  change alignment.cost≤ _ at halign
  change supports.cost≤ _ at hsupp
  change catalogue.cost=_ at hcat
  change grid.cost≤ _ at hgrid
  rw [hgridlen] at hgrid
  have hm := Nat.mul_le_mul_left
    (48+5*(26*L G.n+1)+64*(Nat.clog 2 ((buildRuntimeNamedSupportPrelude data howner hpivots cache computed).val.grid.grid.len+2)+1)) hlen
  unfold buildRuntimeNamedSupportPrelude
  simp only [Comp.cost,List.length_append]
  change index.cost+base.cost+attachments.cost+blockNames.cost+stateNames.cost+scales.cost+
    alignment.cost+supports.cost+catalogue.cost+grid.cost ≤
      index.cost+10*G.n+98*(reducedGraph G T).m+
      (20*treeQueryOverhead+1193)*computed.prepared.partition.size+
      (20*treeQueryOverhead+137)*computed.prepared.packing.arrays.inverse.size+
      52*computed.prepared.arcs.length+7+
      ((Nat.log 2 computed.prepared.partition.size+1)*(100*(Nat.log 2 G.n+1)+73)+
        11+160*(Nat.log 2 G.n+1)+126+3*Nat.clog 2 (index.val.size+2)+61+5*(26*L G.n+1)+
        64*(Nat.clog 2 ((buildRuntimeNamedSupportPrelude data howner hpivots cache computed).val.grid.grid.len+2)+1))*index.val.size
  change base.cost≤10*G.n+98*(reducedGraph G T).m+20*computed.prepared.partition.size+
    49*computed.prepared.packing.arrays.inverse.size+52*computed.prepared.arcs.length+5 at hbase
  nlinarith
end SSSP.Local
