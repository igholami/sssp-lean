import SSSP.Local.RuntimeTreeBlockEdges
import SSSP.Primitives.BucketConstruction

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
variable {G : PosGraph} (P : RadialParams G) {n b : ℕ}
  (index : StateVertex P ≃ Fin n) (block : Fin n → Fin b)

def buildRuntimeInternalBuckets (arcs : List (StoredArcRecord P)) :
    Comp (Fin b → List (Fin n × Fin n × ℝ)) :=
  Comp.bind (readRuntimeIntrastateRecords P index block arcs) fun records =>
    buildBuckets Prod.fst Prod.snd records

theorem buildRuntimeInternalBuckets_mem (arcs : List (StoredArcRecord P))
    (B : Fin b) (u v : Fin n) (w : ℝ) :
    (u,v,w)∈(buildRuntimeInternalBuckets P index block arcs).val B ↔
      ∃x y e,(x,y,ArcKind.intrastate e)∈arcs ∧ B=block (index x) ∧ u=index x ∧ v=index y ∧ w=G.w e := by
  simp only [buildRuntimeInternalBuckets,Comp.bind_val',buildBuckets_mem]
  constructor
  · rintro ⟨⟨C,x,y,t⟩,hm,hC,hfields⟩
    dsimp only at hC hfields
    cases hfields
    subst C
    exact (readRuntimeIntrastateRecords_mem P index block arcs B u v w).mp hm
  · intro h
    exact ⟨(B,u,v,w),(readRuntimeIntrastateRecords_mem P index block arcs B u v w).mpr h,rfl,rfl⟩

theorem readRuntimeIntrastateRecords_length (arcs : List (StoredArcRecord P)) :
    (readRuntimeIntrastateRecords P index block arcs).val.length ≤ arcs.length := by
  rw [readRuntimeIntrastateRecords_val]
  exact List.length_filterMap_le _ _

theorem buildRuntimeInternalBuckets_cost (arcs : List (StoredArcRecord P)) :
    (buildRuntimeInternalBuckets P index block arcs).cost ≤ b+11*arcs.length := by
  have hc := readRuntimeIntrastateRecords_cost P index block arcs
  have hl := readRuntimeIntrastateRecords_length P index block arcs
  simp only [buildRuntimeInternalBuckets,Comp.bind_cost',buildBuckets_cost]
  omega

theorem buildRuntimeInternalBuckets_total_length (arcs : List (StoredArcRecord P)) :
    ((List.finRange b).map (fun B => ((buildRuntimeInternalBuckets P index block arcs).val B).length)).sum ≤ arcs.length := by
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  simp only [buildRuntimeInternalBuckets,Comp.bind_val',buildBuckets_val]
  exact (bucket_sum_length Prod.fst Prod.snd _).le.trans (readRuntimeIntrastateRecords_length P index block arcs)

variable (partition : RuntimeBlockPartition P index)
  (arcs : List (StoredArcRecord P)) (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind)

include ha in
theorem runtimeInternalBucket_valid (B : Fin partition.size)
    (r : Fin n × Fin n × ℝ)
    (hr : r∈(buildRuntimeInternalBuckets P index partition.stateBlock arcs).val B) :
    partition.stateBlock r.1=B ∧ partition.stateBlock r.2.1=B ∧ 0≤r.2.2 := by
  obtain ⟨x,y,e,he,hB,hu,hv,hw⟩ :=
    (buildRuntimeInternalBuckets_mem P index partition.stateBlock arcs B r.1 r.2.1 r.2.2).mp hr
  have hs := (partition.same_iff x y).mpr (Relation.ReflTransGen.single ⟨e,(ha x y _).mp he⟩)
  exact ⟨hu ▸ hB.symm,hv ▸ hs.symm.trans hB.symm,hw ▸ G.w_nonneg e⟩

end SSSP.Local
