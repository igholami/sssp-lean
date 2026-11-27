import SSSP.Local.RuntimeMiddleOriginalRecords
import SSSP.Local.RuntimeMiddleForestSemantics
import SSSP.Local.ClassedRecordedJoinForest
import SSSP.Primitives.GroupedEquivalenceTransport
import SSSP.Primitives.WeightedRecordConnectivity

/-! Actual separate-grid class boundaries compare rounded middle records to
the original stored event weights within the queried runtime block. -/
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
    {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}

 theorem runtimeMiddleEvent_class_boundaries (B : Fin computed.prepared.partition.size)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (i : Fin grid.grid.len)
    (event : RuntimeMiddleJoinEvent p prelude) (hB : event.original.1=B) :
    (event.lower<grid.grid.base i ↔event.original.2.weight<grid.grid.base i) ∧
      (event.lower≤grid.grid.base i ↔event.original.2.weight<2*grid.grid.base i) := by
  subst B
  obtain ⟨hi,heq⟩ := event.grid_class grid hgrid
  let record : ClassifiedJoinRecord grid.grid computed.prepared.packing.arrays.inverse.size :=
    ⟨(event.original.2.source,event.original.2.target,event.original.2.weight),⟨event.classID.val,hi⟩,
      event.lower,heq,event.lower_le,event.upper_lt⟩
  exact ⟨record.strict_boundary i,record.class_boundary i⟩

namespace RuntimeMiddleJoinForest
variable (out : RuntimeMiddleJoinForest p prelude hlarge representative)

 theorem originals_stable (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size)
    (hr : record∈out.source.originalRecords) :
    computed.prepared.partition.stateBlock record.1=computed.prepared.partition.stateBlock record.2.1 := by
  obtain ⟨event,_,rfl⟩ := List.mem_map.mp hr
  exact (RuntimeMiddleJoinEvent.source_block p prelude event).trans
    (RuntimeMiddleJoinEvent.target_block p prelude event).symm

 theorem strict_edge_original_iff (B : Fin computed.prepared.partition.size)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (i : Fin grid.grid.len)
    (a b : Fin computed.prepared.packing.arrays.inverse.size) (ha : computed.prepared.partition.stateBlock a=B) :
    strictWeightedRecordEdge out.records (grid.grid.base i) a b ↔
      strictWeightedRecordEdge out.source.originalRecords (grid.grid.base i) a b := by
  constructor
  · rintro ⟨w,hr,hw⟩
    rw [out.records_eq] at hr
    obtain ⟨event,he,heq⟩ := List.mem_map.mp hr
    have hs := congrArg Prod.fst heq
    have ht := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.1) heq
    have hweight := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
    have hB : event.original.1=B := (RuntimeMiddleJoinEvent.source_block p prelude event).symm.trans
      ((congrArg computed.prepared.partition.stateBlock hs).trans ha)
    have hb := (runtimeMiddleEvent_class_boundaries B grid hgrid i event hB).1.mp (hweight.trans_lt hw)
    refine ⟨event.original.2.weight,List.mem_map.mpr ⟨event,out.ordered_perm.mem_iff.mp he,?_⟩,hb⟩
    exact Prod.ext hs (Prod.ext ht rfl)
  · rintro ⟨w,hr,hw⟩
    obtain ⟨event,he,heq⟩ := List.mem_map.mp hr
    have hs := congrArg Prod.fst heq
    have ht := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.1) heq
    have hweight := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
    refine ⟨event.lower,?_,event.lower_le.trans_lt (hweight.trans_lt hw)⟩
    rw [out.records_eq]
    exact List.mem_map.mpr ⟨event,out.ordered_perm.mem_iff.mpr he,Prod.ext hs (Prod.ext ht rfl)⟩

 theorem weak_edge_original_iff (B : Fin computed.prepared.partition.size)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (i : Fin grid.grid.len)
    (a b : Fin computed.prepared.packing.arrays.inverse.size) (ha : computed.prepared.partition.stateBlock a=B) :
    thresholdRecordEdge out.records (grid.grid.base i) a b ↔
      strictWeightedRecordEdge out.source.originalRecords (2*grid.grid.base i) a b := by
  constructor
  · rintro ⟨w,hr,hw⟩
    rw [out.records_eq] at hr
    obtain ⟨event,he,heq⟩ := List.mem_map.mp hr
    have hs := congrArg Prod.fst heq
    have ht := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.1) heq
    have hweight := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
    refine ⟨event.original.2.weight,List.mem_map.mpr ⟨event,out.ordered_perm.mem_iff.mp he,Prod.ext hs (Prod.ext ht rfl)⟩,?_⟩
    exact event.upper_lt.trans_le (by have hh : event.lower≤grid.grid.base i :=hweight.trans_le hw;linarith)
  · rintro ⟨w,hr,hw⟩
    obtain ⟨event,he,heq⟩ := List.mem_map.mp hr
    have hs := congrArg Prod.fst heq
    have ht := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.1) heq
    have hweight := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
    have hB : event.original.1=B := (RuntimeMiddleJoinEvent.source_block p prelude event).symm.trans
      ((congrArg computed.prepared.partition.stateBlock hs).trans ha)
    have hb := (runtimeMiddleEvent_class_boundaries B grid hgrid i event hB).2.mpr (hweight.trans_lt hw)
    refine ⟨event.lower,?_,hb⟩
    rw [out.records_eq]
    exact List.mem_map.mpr ⟨event,out.ordered_perm.mem_iff.mpr he,Prod.ext hs (Prod.ext ht rfl)⟩

 theorem strict_paths_original_iff (B : Fin computed.prepared.partition.size)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (i : Fin grid.grid.len)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B) :
    Relation.EqvGen (strictWeightedRecordEdge out.records (grid.grid.base i)) u v ↔
      Relation.EqvGen (strictWeightedRecordEdge out.source.originalRecords (grid.grid.base i)) u v := by
  constructor
  · intro path
    exact eqvGen_transport_group computed.prepared.partition.stateBlock B
      (fun a b hab =>by obtain ⟨w,hw,_⟩:=hab;exact out.records_stable (a,b,w) hw)
      (fun a b hab ha =>(out.strict_edge_original_iff B grid hgrid i a b ha).mp hab) path hu
  · intro path
    exact eqvGen_transport_group computed.prepared.partition.stateBlock B
      (fun a b hab =>by obtain ⟨w,hw,_⟩:=hab;exact out.originals_stable (a,b,w) hw)
      (fun a b hab ha =>(out.strict_edge_original_iff B grid hgrid i a b ha).mpr hab) path hu

 theorem weak_paths_original_iff (B : Fin computed.prepared.partition.size)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (i : Fin grid.grid.len)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B) :
    Relation.EqvGen (thresholdRecordEdge out.records (grid.grid.base i)) u v ↔
      Relation.EqvGen (strictWeightedRecordEdge out.source.originalRecords (2*grid.grid.base i)) u v := by
  constructor
  · intro path
    exact eqvGen_transport_group computed.prepared.partition.stateBlock B
      (fun a b hab =>by obtain ⟨w,hw,_⟩:=hab;exact out.records_stable (a,b,w) hw)
      (fun a b hab ha =>(out.weak_edge_original_iff B grid hgrid i a b ha).mp hab) path hu
  · intro path
    exact eqvGen_transport_group computed.prepared.partition.stateBlock B
      (fun a b hab =>by obtain ⟨w,hw,_⟩:=hab;exact out.originals_stable (a,b,w) hw)
      (fun a b hab ha =>(out.weak_edge_original_iff B grid hgrid i a b ha).mpr hab) path hu

end RuntimeMiddleJoinForest
end SSSP.Local
