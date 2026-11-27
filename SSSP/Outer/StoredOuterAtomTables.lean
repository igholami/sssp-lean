import SSSP.Outer.OuterAtoms

/-! Execute the numeric part construction, group its vertices/internal arcs,
and pack all local vertex identifiers through one shared forward array. The
returned tables retain the actual values consumed by subsequent atom readers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) (ctx : OuterGridCtx D cert hmst)

structure StoredOuterAtomTables where
  part : Fin (outerStateGraph D cert hmst).N → Fin (outerNumParts D cert hmst ctx)
  part_eq : part = outerPartOf D cert hmst ctx
  records : MaterializedPartition (outerStateGraph D cert hmst).N
    (outerStateGraph D cert hmst).M (outerNumParts D cert hmst ctx)
  vertices_mem : ∀p v,v ∈ records.vertices p ↔ part v = p
  vertices_nodup : ∀p,(records.vertices p).Nodup
  arcs_mem : ∀p e,e ∈ records.arcs p ↔
    part ((outerStateGraph D cert hmst).src e) = p ∧
    part ((outerStateGraph D cert hmst).dst e) = p ∧
    (outerStateGraph D cert hmst).src e ≠ (outerStateGraph D cert hmst).dst e
  packing : PartitionVertexPacking part records.vertices

noncomputable def buildStoredOuterAtomTables : Comp (StoredOuterAtomTables D cert hmst ctx) := by
  let parts := outerPartConstruction D cert hmst ctx
  let records := materializePartition (outerStateGraph D cert hmst).src
    (outerStateGraph D cert hmst).dst parts.val.part
  have hmem : ∀p v,v ∈ records.val.vertices p ↔ parts.val.part v = p :=
    materializePartition_mem_vertices _ _ _
  have hnd : ∀p,(records.val.vertices p).Nodup := by
    intro p
    rw [materializePartition_vertices]
    exact (List.nodup_finRange _).filter _
  let packing := buildPartitionVertexPacking parts.val.part records.val.vertices hmem hnd
  exact {
    val := {
      part := parts.val.part
      part_eq := rfl
      records := records.val
      vertices_mem := hmem
      vertices_nodup := hnd
      arcs_mem := materializePartition_mem_arcs _ _ _
      packing := packing.val }
    trace := parts.trace++records.trace++packing.trace }

 theorem outerPartVertices_sum_length :
    (∑p : Fin (outerNumParts D cert hmst ctx), (outerPartVertices D cert hmst ctx p).length) =
      (outerStateGraph D cert hmst).N := by
  have h := bucket_sum_length (outerPartOf D cert hmst ctx) id
    (List.finRange (outerStateGraph D cert hmst).N)
  simpa only [outerPartVertices,outerPartRecords,materializePartition_vertices,
    List.length_map,List.length_finRange] using h

 theorem outerPartRecords_cost :
    (outerPartRecords D cert hmst ctx).cost ≤
      6*(outerStateGraph D cert hmst).N+14*(outerStateGraph D cert hmst).M := by
  have hc := materializePartition_cost (outerStateGraph D cert hmst).src
    (outerStateGraph D cert hmst).dst (outerPartOf D cert hmst ctx)
  have hs : outerNumParts D cert hmst ctx ≤ (outerStateGraph D cert hmst).N :=
    (outerPartConstruction D cert hmst ctx).val.size_le
  change (outerPartRecords D cert hmst ctx).cost ≤ _ at hc
  omega

 theorem outerPartVertexPacking_cost :
    (outerPartVertexPacking D cert hmst ctx).cost ≤ 8*(outerStateGraph D cert hmst).N := by
  have hc := buildPartitionVertexPacking_cost (outerPartOf D cert hmst ctx)
    (outerPartVertices D cert hmst ctx) (outerPartVertices_mem D cert hmst ctx)
    (outerPartVertices_nodup D cert hmst ctx)
  have hs : outerNumParts D cert hmst ctx ≤ (outerStateGraph D cert hmst).N :=
    (outerPartConstruction D cert hmst ctx).val.size_le
  change (outerPartVertexPacking D cert hmst ctx).cost = _ at hc
  rw [←List.ofFn_eq_map,List.sum_ofFn] at hc
  change (outerPartVertexPacking D cert hmst ctx).cost =
    (outerStateGraph D cert hmst).N+3*outerNumParts D cert hmst ctx+
      4*(∑p : Fin (outerNumParts D cert hmst ctx),(outerPartVertices D cert hmst ctx p).length) at hc
  rw [outerPartVertices_sum_length D cert hmst ctx] at hc
  omega

 theorem buildStoredOuterAtomTables_cost :
    (buildStoredOuterAtomTables D cert hmst ctx).cost ≤
      (outerPartConstruction D cert hmst ctx).cost+
        14*((outerStateGraph D cert hmst).N+(outerStateGraph D cert hmst).M) := by
  have hr := outerPartRecords_cost D cert hmst ctx
  have hp := outerPartVertexPacking_cost D cert hmst ctx
  have ht : (buildStoredOuterAtomTables D cert hmst ctx).cost =
      (outerPartConstruction D cert hmst ctx).cost+(outerPartRecords D cert hmst ctx).cost+
        (outerPartVertexPacking D cert hmst ctx).cost := by
    unfold buildStoredOuterAtomTables
    simp only [Comp.cost,List.length_append]
    rfl
  rw [ht]
  omega

end SSSP.Outer
