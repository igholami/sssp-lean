import SSSP.Outer.StoredAugmentedNetwork
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)
  (edges : StoredPrunedIncidences D cert tables)
  (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
  (records : List (RadialArcRecord (outerRadialParams D cert hmst)))
  (hc : ∀x y kind,(x,y,kind)∈records ↔ (outerRadialParams D cert hmst).HasArc x y kind)

theorem buildStoredAugmentedNetwork_cost :
    (buildStoredAugmentedNetwork data edges tree index records hc).cost≤29*records.length+215*G.n := by
  let ord:=buildStoredAugmentedOrdinaryArcs data edges records hc
  let enter:=buildStoredAugmentedEnterArcs data tables
  let exits:=buildStoredAugmentedExitArcs data
  let steps:=buildStoredAugmentedTreeArcs data tables tree index
  let tail:=appendStoredAugmentedArcs data exits.val steps.val
  let middle:=appendStoredAugmentedArcs data enter.val tail.val
  let merged:=appendStoredAugmentedArcs data ord.val middle.val
  let array:=copyWordListToArray merged.val (#[] : Array (StoredAugmentedArc data))
  let buckets:=buildBuckets (fun e : Fin array.val.size=>array.val[e.val].source) id (List.finRange array.val.size)
  have co : ord.cost≤21*records.length:=buildStoredAugmentedOrdinaryArcs_cost data edges records hc
  have ci : enter.cost≤96*G.n:=buildStoredAugmentedEnterArcs_cost data tables
  have ce : exits.cost≤17*G.n:=buildStoredAugmentedExitArcs_cost data
  have cs : steps.cost≤44*G.n:=buildStoredAugmentedTreeArcs_cost data tables tree index
  have lo : ord.val.length=records.length:=buildStoredAugmentedOrdinaryArcs_length data edges records hc
  have li : enter.val.length≤4*G.n:=buildStoredAugmentedEnterArcs_length data tables
  have le : exits.val.length≤G.n:=buildStoredAugmentedExitArcs_length data
  have ls : steps.val.length≤2*G.n:=buildStoredAugmentedTreeArcs_length data tables tree index
  have ct : tail.cost=2*exits.val.length:=appendStoredAugmentedArcs_cost data _ _
  have cm : middle.cost=2*enter.val.length:=appendStoredAugmentedArcs_cost data _ _
  have ca : merged.cost=2*ord.val.length:=appendStoredAugmentedArcs_cost data _ _
  have lm : merged.val.length≤records.length+7*G.n := by
    simp only [merged,middle,tail,appendStoredAugmentedArcs_val,List.length_append]
    omega
  have la : array.val.size=merged.val.length := by
    simpa only [Array.length_toList,Array.toList_empty,List.nil_append] using
      congrArg List.length (copyWordListToArray_val merged.val (#[] : Array (StoredAugmentedArc data)))
  have cp : array.cost=2*merged.val.length:=copyWordListToArray_cost _ _
  have cb : buckets.cost=data.size+4*array.val.size := by
    simp only [buckets,buildBuckets_cost,List.length_finRange]
  have hn : data.size≤6*G.n:=data.size_le
  unfold buildStoredAugmentedNetwork
  simp only [Comp.cost,List.length_append]
  change ord.cost+enter.cost+exits.cost+steps.cost+tail.cost+middle.cost+merged.cost+array.cost+buckets.cost≤_
  omega

theorem buildStoredAugmentedNetwork_size :
    (buildStoredAugmentedNetwork data edges tree index records hc).val.arcs.size≤records.length+7*G.n := by
  have lo:=buildStoredAugmentedOrdinaryArcs_length data edges records hc
  have li:=buildStoredAugmentedEnterArcs_length data tables
  have le:=buildStoredAugmentedExitArcs_length data
  have ls:=buildStoredAugmentedTreeArcs_length data tables tree index
  change (copyWordListToArray
    (appendStoredAugmentedArcs data (buildStoredAugmentedOrdinaryArcs data edges records hc).val
      (appendStoredAugmentedArcs data (buildStoredAugmentedEnterArcs data tables).val
        (appendStoredAugmentedArcs data (buildStoredAugmentedExitArcs data).val
          (buildStoredAugmentedTreeArcs data tables tree index).val).val).val).val
      (#[] : Array (StoredAugmentedArc data))).val.size≤_
  have hp:=copyWordListToArray_val
    (appendStoredAugmentedArcs data (buildStoredAugmentedOrdinaryArcs data edges records hc).val
      (appendStoredAugmentedArcs data (buildStoredAugmentedEnterArcs data tables).val
        (appendStoredAugmentedArcs data (buildStoredAugmentedExitArcs data).val
          (buildStoredAugmentedTreeArcs data tables tree index).val).val).val).val
      (#[] : Array (StoredAugmentedArc data))
  have hl:=congrArg List.length hp
  simp only [Array.length_toList,Array.toList_empty,List.nil_append,appendStoredAugmentedArcs_val,List.length_append] at hl
  simp only [appendStoredAugmentedArcs_val]
  omega
end SSSP.Outer
