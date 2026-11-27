import SSSP.Local.RuntimeTinyJoinOrder

/-! The copied tiny event stream connects exactly the actual representative
classes. Every retained selected edge is present, and no join crosses a class. -/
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

namespace RuntimeTinyJoinEvents
variable (out : RuntimeTinyJoinEvents p prelude)

def unionOps : List (UFOp computed.prepared.packing.arrays.inverse.size) :=
  out.records.map (fun record =>.union record.1 record.2.1)

 theorem contains_retained (B : Fin computed.prepared.partition.size)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(prelude.components B).retained) :
    runtimeTinyJoinRecord B e∈out.records := by
  rw [out.records_eq,readRuntimeTinyJoinEvents_val,out.orders_eq]
  apply List.mem_flatMap.mpr
  refine ⟨B,List.mem_finRange _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(prelude.components B).components.representative ((computed.trees B).block.graph.u e),List.mem_finRange _,?_⟩
  apply List.mem_map.mpr
  refine ⟨e,?_,rfl⟩
  exact (storedTinyOrder_mem p prelude B _ e).mpr ⟨he,rfl⟩

 theorem unions_preserve (representative : RuntimeTinyRepresentativeArray p prelude)
    {u v : Fin computed.prepared.packing.arrays.inverse.size} (h : ufEquiv out.unionOps u v) :
    representative.val u=representative.val v := by
  induction h with
  | rel a b hab =>
    obtain ⟨record,hr,he⟩ := List.mem_map.mp hab
    have he' : record.1=a ∧record.2.1=b := by simpa only [UFOp.union.injEq] using he
    have hgroup := RuntimeTinyJoinEvents.group_stable p prelude representative out record hr
    rw [he'.1,he'.2] at hgroup
    exact hgroup
  | refl a => rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂

 theorem block_reachable (B : Fin computed.prepared.partition.size)
    {u v : Fin (computed.trees B).block.graph.n}
    (h : ReachableIn (computed.trees B).block.graph (prelude.components B).retained.toFinset u v) :
    ufEquiv out.unionOps ((computed.trees B).block.embed u) ((computed.trees B).block.embed v) := by
  obtain ⟨walk,hw⟩ := h
  induction walk with
  | nil x => exact .refl _
  | @cons x y z e hxy rest ih =>
    have he : e∈(prelude.components B).retained := List.mem_toFinset.mp hw.1
    have hrecord := out.contains_retained B e he
    have hrel : ufEquiv out.unionOps
        ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))
        ((computed.trees B).block.embed ((computed.trees B).block.graph.v e)) :=
      Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨runtimeTinyJoinRecord B e,hrecord,rfl⟩)
    rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hx,hy] at hrel
      exact .trans _ _ _ hrel (ih hw.2)
    · rw [hx,hy] at hrel
      exact .trans _ _ _ (.symm _ _ hrel) (ih hw.2)

 theorem union_iff_representative (representative : RuntimeTinyRepresentativeArray p prelude)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    ufEquiv out.unionOps u v ↔representative.val u=representative.val v := by
  constructor
  · exact out.unions_preserve representative
  · intro he
    let B := computed.prepared.partition.stateBlock u
    let C := computed.prepared.partition.stateBlock v
    obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp rfl
    obtain ⟨j,hj⟩ := ((computed.trees C).block.range_iff v).mp rfl
    have hrep : (computed.trees B).block.embed ((prelude.components B).components.representative i)=
        (computed.trees C).block.embed ((prelude.components C).components.representative j) := by
      rw [←representative.property,←representative.property,hi,hj]
      exact he
    have hBC : B=C := by
      by_contra hne
      exact runtimeBlockEmbeds_disjoint B C hne _ _ hrep
    have hvB : computed.prepared.partition.stateBlock v=B := hBC.symm
    obtain ⟨j',hj'⟩ := ((computed.trees B).block.range_iff v).mp hvB
    have he' : (computed.trees B).block.embed ((prelude.components B).components.representative i)=
        (computed.trees B).block.embed ((prelude.components B).components.representative j') := by
      rw [←representative.property,←representative.property,hi,hj']
      exact he
    have hlocal : (prelude.components B).components.representative i=
        (prelude.components B).components.representative j' :=
      (computed.trees B).block.injective he'
    rw [←hi,←hj']
    exact out.block_reachable B (((prelude.components B).components.same_iff _ _).mp hlocal)

end RuntimeTinyJoinEvents
end SSSP.Local
