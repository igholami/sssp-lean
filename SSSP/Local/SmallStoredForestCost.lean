import SSSP.Local.SmallStoredForest
import SSSP.Local.RecordedForestGridSize

/-! Work bound for the actual small-branch forest. Only selected MST records
are comparison-sorted; their number is at most the vertex count. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem buildSmallMSTRecords_cost (G : PosGraph) :
    (buildSmallMSTRecords G).cost≤(buildMSTSelection G.toMultigraph G.connected G.n_pos).cost+6*G.n := by
  unfold buildSmallMSTRecords
  rw [Comp.bind_cost']
  generalize hselection : (buildMSTSelection G.toMultigraph G.connected G.n_pos).val=selection
  change (buildMSTSelection G.toMultigraph G.connected G.n_pos).cost+(readSmallMSTRecords G selection.selected).cost≤_
  apply Nat.add_le_add_left
  rw [readSmallMSTRecords_cost]
  apply Nat.mul_le_mul_left
  have hc:=selection.tree.card_edges G.n_pos
  rw [←selection.selected_spec,List.toFinset_card_of_nodup selection.selected_nodup] at hc
  omega

 theorem buildSmallStoredForestFromMST_cost (G : PosGraph) (mst : SmallMSTRecords G) :
    (buildSmallStoredForestFromMST G mst).cost≤
      70*Nat.clog 2 (G.n+2)*G.n+3*G.n*ufB1 G.n+720*G.n+2 := by
  let source:=buildRecordedJoinForest (Comp.pure mst.records)
  let grid:=gridRecordedJoinForest source
  have hr : ∀r∈grid.val.source.records,0≤r.2.2 := fun r hr=>le_of_lt (mst.positive r hr)
  let flat:=flattenForestClasses grid.val.source.forest (smallForestTerminal grid.val) grid.val.classes
  let height:=buildRoundedForestHeights grid.val (grid.val.source.height_nonnegative hr)
  let pruned:=TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest (smallForestTerminal grid.val) height.val.val
  let e:=mst.records.length
  let size:=G.n+(sortLocalJoinRecords mst.records).val.length
  let logn:=Nat.clog 2 (G.n+2)
  have he : e≤G.n := by have h:=mst.records_length;omega
  have hsize : size≤2*G.n := by simp only [size,sortLocalJoinRecords_length];omega
  have hlog : Nat.clog 2 (e+2)≤logn := Nat.clog_mono_right 2 (by omega)
  have hgridlen : grid.val.grid.len≤e := gridRecordedJoinForest_len source
  have hgridlog : Nat.clog 2 (grid.val.grid.len+2)≤logn := Nat.clog_mono_right 2 (by omega)
  have hsource:=buildRecordedJoinForest_cost (Comp.pure mst.records) G.n_pos
  simp only [Comp.pure_cost,Nat.zero_add,Comp.pure_val] at hsource
  have hgrid:=gridRecordedJoinForest_cost source
  have hflat:=flattenForestClasses_cost grid.val.source.forest (smallForestTerminal grid.val) grid.val.classes
  have hheight:=buildRoundedForestHeights_cost grid.val (grid.val.source.height_nonnegative hr)
  have hpruned:=TerminalForestPruning.buildTerminalPrunedForest_cost flat.val.rewired.forest (smallForestTerminal grid.val) height.val.val
  have hfirst : 6*Nat.clog 2 (e+2)*e≤6*logn*G.n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 6 hlog) he
  have hclass : (21+32*(Nat.clog 2 (grid.val.grid.len+2)+1))*size≤(53+32*logn)*(2*G.n) :=
    Nat.mul_le_mul (by omega) hsize
  change source.cost≤3*Nat.clog 2 (e+2)*e+106*e+3*G.n*ufB1 G.n+40*G.n+1 at hsource
  change grid.cost≤source.cost+3*Nat.clog 2 (e+2)*e+20*e+
    (21+32*(Nat.clog 2 (grid.val.grid.len+2)+1))*size at hgrid
  change flat.cost≤55*size+2*G.n+1 at hflat
  change height.cost=5*size at hheight
  change pruned.cost≤110*size+2*G.n+3 at hpruned
  simp only [buildSmallStoredForestFromMST,Comp.cost,Comp.bind,Comp.pure,List.length_append,List.length_nil,Nat.add_zero]
  change grid.trace.length+(flat.trace.length+(height.trace.length+pruned.trace.length))≤_
  simp only [Comp.cost] at hsource hgrid hflat hheight hpruned
  dsimp only [logn] at hfirst hclass
  nlinarith only [hsource,hgrid,hflat,hheight,hpruned,hfirst,hclass,he,hsize,G.n_pos]
 theorem buildSmallStoredForest_cost (G : PosGraph) :
    (buildSmallStoredForest G).cost≤(buildMSTSelection G.toMultigraph G.connected G.n_pos).cost+
      70*Nat.clog 2 (G.n+2)*G.n+3*G.n*ufB1 G.n+726*G.n+2 := by
  have hmst:=buildSmallMSTRecords_cost G
  have hforest:=buildSmallStoredForestFromMST_cost G (buildSmallMSTRecords G).val
  rw [buildSmallStoredForest,Comp.bind_cost']
  omega
end SSSP.Local
