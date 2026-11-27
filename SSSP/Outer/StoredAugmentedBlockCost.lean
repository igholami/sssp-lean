import SSSP.Outer.StoredAugmentedBlockPartition
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}

theorem buildStoredAugmentedBlockPartition_cost (network : StoredAugmentedNetwork data) :
    ((buildStoredAugmentedBlockPartition network).cost : ℝ)≤
      119*(network.arcs.size : ℝ)+13*(data.size : ℝ)+110*(data.size : ℝ)*tau data.size := by
  let pairs:=readStoredAugmentedBlockPairs network (List.finRange network.arcs.size)
  let labels:=buildComponentLabels pairs.val
  let reps:=collectComponentRepresentatives labels.val.representative (List.finRange data.size)
  have hfixed : ∀v,v∈reps.val ↔ labels.val.representative v=v := by
    intro v
    simp only [reps,collectComponentRepresentatives_val,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  have hmem : ∀v,labels.val.representative v∈reps.val:=fun v=>(hfixed _).mpr (labels.val.idempotent v)
  have hnd : reps.val.Nodup := by
    simp only [reps,collectComponentRepresentatives_val]
    exact (List.nodup_finRange data.size).filter _
  let packing:=packVertices reps.val hnd
  let equiv:=packing.val.equivSubtype hnd
  have hsize : packing.val.inverse.size=reps.val.length := by
    simpa only [Array.length_toList] using congrArg List.length packing.val.inverse_eq
  let first:=data.index (.ord ((outerRadialParams D cert hmst).inNativeState ⟨0,G.n_pos⟩))
  have hnonempty : 0<packing.val.inverse.size := by
    rw [hsize]
    exact List.length_pos_of_mem (hmem first)
  let initial:=Comp.emitN .arrayWrite data.size (fun _ : Fin data.size=>(⟨0,hnonempty⟩ : Fin packing.val.inverse.size))
  let blockId : Fin data.size→Fin packing.val.inverse.size:=fun v=>equiv ⟨labels.val.representative v,hmem v⟩
  let table:=copyRuntimeBlockTable labels.val.representative (fun r=>r∈reps.val) hmem equiv
    (List.finRange data.size) initial.val
  have hn : 1≤data.size := by
    have h:=first.isLt
    change first.val<data.size at h
    omega
  have hplen : pairs.val.length≤network.arcs.size := by
    rw [readStoredAugmentedBlockPairs_val]
    exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n:=network.arcs.size))
  have hrlen : reps.val.length≤data.size := by
    rw [collectComponentRepresentatives_val]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=data.size))
  have hp:=readStoredAugmentedBlockPairs_cost network (List.finRange network.arcs.size)
  simp only [List.length_finRange] at hp
  change pairs.cost≤9*network.arcs.size at hp
  have hpR : (pairs.cost : ℝ)≤9*(network.arcs.size : ℝ):=by exact_mod_cast hp
  have hl:=buildComponentLabels_cost hn pairs.val
  change (labels.cost : ℝ)≤110*((pairs.val.length : ℝ)+(data.size : ℝ)*tau data.size) at hl
  have hplenR : (pairs.val.length : ℝ)≤network.arcs.size:=by exact_mod_cast hplen
  have hr:=collectComponentRepresentatives_cost labels.val.representative (List.finRange data.size)
  simp only [List.length_finRange] at hr
  change reps.cost≤3*data.size at hr
  have hrR : (reps.cost : ℝ)≤3*(data.size : ℝ):=by exact_mod_cast hr
  have hk : packing.cost≤6*data.size:=by rw [packVertices_cost];omega
  have hkR : (packing.cost : ℝ)≤6*(data.size : ℝ):=by exact_mod_cast hk
  have hi : initial.cost=data.size:=Comp.emitN_cost _ _ _
  have ht : table.cost=3*data.size:=by rw [copyRuntimeBlockTable_cost,List.length_finRange]
  have htR : (table.cost : ℝ)=3*(data.size : ℝ):=by exact_mod_cast ht
  have hs : (buildStoredAugmentedBlockPartition network).cost=
      pairs.cost+labels.cost+reps.cost+packing.cost+initial.cost+table.cost := by
    unfold buildStoredAugmentedBlockPartition
    simp only [Comp.cost,List.length_append]
    rfl
  have hN : (data.size : ℝ)=(ordinary.arrays.inverse.size : ℝ)+
      ((data.special.inverse.size : ℝ)+(data.special.inverse.size : ℝ)) := by
    simp only [StoredAugmentedStatePacking.size,Nat.cast_add]
  rw [hN] at hl hrR hkR htR
  rw [hs,hi]
  push_cast
  nlinarith
end SSSP.Outer
