import SSSP.Auxiliary.AtomComponentRuntime
import SSSP.Primitives.ComponentPacking
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))

structure AtomVertexPacking where
 buckets : AtomVertexBuckets C
 packed : ComponentPackingState (auxGraph D cert).n
 catalog : packed.inverses.map Prod.fst = C.components.representatives
 inverse_spec : ∀c arr,(c,arr)∈packed.inverses → arr.toList=atomVertList D cert c
 position : ∀v,packed.index v = vertexPosition 0 (atomVertList D cert (C.components.representative v)) v

noncomputable def buildAtomVertexPacking : Comp (AtomVertexPacking C) :=
 let bucketsRun := buildAtomVertexBuckets C
 Comp.bind (⟨⟨bucketsRun.val,rfl⟩,bucketsRun.trace⟩ : Comp {out : AtomVertexBuckets C // out=bucketsRun.val}) fun buckets =>
 Comp.bind (Comp.emitN .arrayWrite (auxGraph D cert).n (fun _ => (none : Option ℕ))) fun initial =>
 let run := packComponentLists buckets.val.vertices C.components.representatives initial
 have hmem : ∀c v,v∈buckets.val.vertices c ↔ C.components.representative v=c := by
   intro c v
   rw [buckets.property]
   change v∈(buildBuckets C.components.representative id (List.finRange (auxGraph D cert).n)).val c ↔ _
   rw [buildBuckets_mem]
   simp only [List.mem_finRange,true_and,id_eq]
   constructor
   · rintro ⟨a,ha,hv⟩; subst a; exact ha
   · intro h; exact ⟨v,h,rfl⟩
 have hnd : ∀c,(buckets.val.vertices c).Nodup := by
   intro c
   rw [buckets.property]
   change ((buildBuckets C.components.representative id (List.finRange (auxGraph D cert).n)).val c).Nodup
   rw [buildBuckets_val,List.map_id]
   exact (List.nodup_finRange _).filter _
 {val := {
   buckets := buckets.val
   packed := run.val
   catalog := packComponentLists_catalog _ _ _
   inverse_spec := by
     intro c arr hc
     have hvertices := packComponentLists_inverse buckets.val.vertices C.components.representatives initial c arr hc
     have hcmem : c∈C.components.representatives := by
       have hm : c∈run.val.inverses.map Prod.fst := List.mem_map.mpr ⟨(c,arr),hc,rfl⟩
       rw [packComponentLists_catalog] at hm
       exact hm
     exact hvertices.trans (buckets.val.exact c ((C.components.representatives_mem c).mp hcmem))
   position := by
     intro v
     have hp := packComponentLists_index C.components.representative buckets.val.vertices hmem hnd
       C.components.representatives initial v (C.components.representative_mem v)
     have hf := (C.components.same_iff v _).mpr (C.components.related v)
     have he := buckets.val.exact (C.components.representative v) hf.symm
     exact hp.trans (congrArg (fun vs=>vertexPosition 0 vs v) he)
 },trace := run.trace}

theorem buildAtomVertexPacking_cost :
 (buildAtomVertexPacking C).cost ≤ 11*(auxGraph D cert).n := by
 let buckets := (buildAtomVertexBuckets C).val
 have hb := buildAtomVertexBuckets_cost C
 have hn : C.components.representatives.length ≤ (auxGraph D cert).n := by
   simpa only [Fintype.card_fin] using C.components.representatives_nodup.length_le_card
 have hs : (C.components.representatives.map (fun c=>(buckets.vertices c).length)).sum ≤
   (auxGraph D cert).n := by
   rw [← List.sum_toFinset _ C.components.representatives_nodup]
   calc
    _ ≤ ∑ c : Fin (auxGraph D cert).n, (buckets.vertices c).length :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (auxGraph D cert).n := by
      change (∑c : Fin (auxGraph D cert).n,
        ((buildBuckets C.components.representative id (List.finRange (auxGraph D cert).n)).val c).length) = _
      simp_rw [buildBuckets_val]
      rw [bucket_sum_length,List.length_finRange]
 unfold buildAtomVertexPacking
 simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
 change (buildAtomVertexBuckets C).cost + ((auxGraph D cert).n +
   (packComponentLists buckets.vertices C.components.representatives (fun _=>none)).cost) ≤ _
 rw [packComponentLists_cost]
 omega

end SSSP.Auxiliary
