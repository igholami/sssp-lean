import SSSP.Local.PackedPivotCorridors
import SSSP.Local.StoredMacroClassification
import SSSP.Primitives.StoredRecordBottleneck

/-! Actual compressed-corridor bottleneck preprocessing and cached owner IDs.
Only the retained corridor sweep, pivot list, and owner array are read. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.OwnerDecomp
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem packing_retraction {n : ℕ} {vs : List (Fin n)}
    (packing : PackedVertexData vs) (hn : vs.Nodup) (default : Fin packing.inverse.size) :
    ∃g : Fin n → Fin packing.inverse.size,∀i,g packing.inverse[i.val]=i := by
  let g : Fin n → Fin packing.inverse.size := fun v =>
    if hv : v∈vs then packing.identifier v hv else default
  refine ⟨g,?_⟩
  intro i
  simp only [g,dif_pos (packing.inverse_mem i)]
  exact (packing.equivSubtype hn).apply_symm_apply i

noncomputable def buildStoredPivotBottleneck {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (D : OwnerDecomp G T b) (corridors : OwnerCorridorData G T b)
    (pivots : List (Fin G.n)) (hn : pivots.Nodup)
    (hpivots : ∀v,v∈pivots ↔v∈pivotSetA G T b)
    (owner : Fin G.n → Fin G.n) (howner : ∀v,owner v=D.owner v)
    (howner_mem : ∀v,owner v∈pivots) (factor : ℕ) :
    Comp (StoredOwnerBottleneck D factor) := by
  let packing:=packVertices pivots hn
  let edges:=collectPivotCorridors corridors pivots
  have he : ∀e∈edges.val,e.src∈pivots ∧e.dst∈pivots := by
    intro e hm
    exact ⟨(collectPivotCorridors_endpoints corridors pivots hpivots e hm).1,
      (collectPivotCorridors_endpoints corridors pivots hpivots e hm).2.1⟩
  let records:=copyPackedPivotCorridors packing.val edges.val he
  have hnonneg : ∀e∈records.val.val,0≤e.2.2 := by
    intro record hr
    have hm : (packing.val.inverse[record.1.val],packing.val.inverse[record.2.1.val],record.2.2)∈
        mapWeightedRecords (fun i =>packing.val.inverse[i.val]) records.val.val :=
      List.mem_map.mpr ⟨record,hr,rfl⟩
    rw [records.val.property] at hm
    obtain ⟨e,heq,hrecord⟩:=List.mem_map.mp hm
    have hw:=congrArg (fun e : WeightedMergeRecord G.n =>e.2.2) hrecord
    rw [←hw,(collectPivotCorridors_endpoints corridors pivots hpivots e heq).2.2.2]
    exact b_T_nonneg T _ _
  let index:=buildStoredRecordBottleneck records.val.val hnonneg
  let scaled:=buildScaledBottleneckIndex index.val.index factor
  let owners:=buildPackedOwners packing.val owner howner_mem
  let unpack : Fin packing.val.inverse.size → Fin G.n :=fun i =>packing.val.inverse[i.val]
  have hmetric : ∀u v,(index.val.index.queryReal u v).val=b_T T (unpack u) (unpack v) := by
    intro u v
    apply index.val.queryReal_eq (fun p q =>b_T T (unpack p) (unpack q))
      (fun p q =>b_T_nonneg T _ _)
    intro p q t ht
    obtain ⟨g,hg⟩:=packing_retraction packing.val hn p
    rw [←weightedRecordReach_pack_iff unpack g hg records.val.val t p q]
    rw [records.val.property,corridor_record_threshold]
    exact collectPivotCorridors_threshold corridors pivots hpivots (unpack p) (unpack q)
      ((hpivots _).mp (packing.val.inverse_mem p))
      ((hpivots _).mp (packing.val.inverse_mem q)) t ht
  have hu : ∀v,unpack (owners.val v).val=D.owner v := by
    intro v
    exact (owners.val v).property.trans (howner v)
  have hf : Function.Injective unpack := by
    intro p q hpq
    apply (packing.val.equivSubtype hn).symm.injective
    exact Subtype.ext hpq
  exact {
    val := {
      count :=packing.val.inverse.size
      size :=index.val.size
      index :=scaled.val.index
      packedOwner :=fun v =>(owners.val v).val
      owner_injective :=by
        intro u v
        rw [←hu u,←hu v]
        exact ⟨congrArg unpack,fun h =>hf h⟩
      exact :=by
        intro u v
        rw [scaled.val.queryReal_eq,hmetric,hu,hu]
        rfl }
    trace :=packing.trace++edges.trace++records.trace++index.trace++scaled.trace++owners.trace }

end SSSP.Local.OwnerDecomp
