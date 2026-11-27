import SSSP.Local.PreparedRuntimeRadialGraph
import SSSP.Local.StateArcEnumerationSize

/-! Recorded work of the actual state, arc and runtime-block preparation. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

theorem buildRuntimeBlockPartition_cost {n : ℕ} (index : StateVertex P≃Fin n)
    (arcs : List (StoredArcRecord P)) (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind) :
    ((buildRuntimeBlockPartition P index arcs ha).cost : ℝ)≤
      115*(arcs.length : ℝ)+13*(n : ℝ)+110*(n : ℝ)*tau n := by
  let pairs := readIntrastatePairs P index arcs
  let labels := buildComponentLabels pairs.val
  let reps := collectComponentRepresentatives labels.val.representative (List.finRange n)
  have hn : 1≤n := by
    have h := (index (P.inNativeState ⟨0,G.n_pos⟩)).isLt
    omega
  have hfixed : ∀v,v∈reps.val ↔ labels.val.representative v=v := by
    intro v
    simp only [reps,collectComponentRepresentatives_val,List.mem_filter,List.mem_finRange,
      true_and,decide_eq_true_eq]
  have hmem : ∀v,labels.val.representative v∈reps.val :=
    fun v => (hfixed _).mpr (labels.val.idempotent v)
  have hnd : reps.val.Nodup := by
    dsimp only [reps]
    rw [collectComponentRepresentatives_val]
    exact (List.nodup_finRange n).filter _
  let packing := packVertices reps.val hnd
  let equiv := packing.val.equivSubtype hnd
  let blockId : Fin n → Fin packing.val.inverse.size := fun v => equiv ⟨labels.val.representative v,hmem v⟩
  let first := index (P.inNativeState ⟨0,G.n_pos⟩)
  let initial := Comp.emitN .arrayWrite n (fun _ : Fin n => blockId first)
  let table := copyRuntimeBlockTable labels.val.representative (fun r=>r∈reps.val) hmem equiv
    (List.finRange n) initial.val
  have hplen : pairs.val.length≤arcs.length := by
    rw [readIntrastatePairs_val]
    exact List.length_filterMap_le _ _
  have hrlen : reps.val.length≤n := by
    rw [collectComponentRepresentatives_val]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=n))
  have hp := readIntrastatePairs_cost P index arcs
  change pairs.cost≤5*arcs.length at hp
  have hpR : (pairs.cost : ℝ)≤5*(arcs.length : ℝ) := by exact_mod_cast hp
  have hl := buildComponentLabels_cost hn pairs.val
  change (labels.cost : ℝ)≤110*((pairs.val.length : ℝ)+(n : ℝ)*tau n) at hl
  have hplenR : (pairs.val.length : ℝ)≤(arcs.length : ℝ) := by exact_mod_cast hplen
  have hr := collectComponentRepresentatives_cost labels.val.representative (List.finRange n)
  rw [List.length_finRange] at hr
  change reps.cost≤3*n at hr
  have hrR : (reps.cost : ℝ)≤3*(n : ℝ) := by exact_mod_cast hr
  have hk : packing.cost≤6*n := by rw [packVertices_cost];omega
  have hkR : (packing.cost : ℝ)≤6*(n : ℝ) := by exact_mod_cast hk
  have hi : initial.cost=n := Comp.emitN_cost _ _ _
  have ht : table.cost=3*n := by rw [copyRuntimeBlockTable_cost,List.length_finRange]
  have htR : (table.cost : ℝ)=3*(n : ℝ) := by exact_mod_cast ht
  have hs : (buildRuntimeBlockPartition P index arcs ha).cost=
      pairs.cost+labels.cost+reps.cost+packing.cost+initial.cost+table.cost := by
    unfold buildRuntimeBlockPartition
    simp only [Comp.cost,List.length_append]
    rfl
  rw [hs,hi]
  push_cast
  nlinarith

theorem prepareRuntimeRadialGraph_cost (tables : StoredRadialTables P) :
    ((prepareRuntimeRadialGraph P tables).cost : ℝ)≤
      11484*(G.m : ℝ)+439*(G.n : ℝ)+440*(G.n : ℝ)*tau (4*G.n) := by
  let packing := buildDenseStatePacking P tables.coordinate tables.coordinate_eq tables.native tables.native_eq
  let nodes := packing.val.arrays.inverse.size
  let physical := buildDensePhysical P packing.val
  let arcs := enumerateStoredStateArcs P tables
  let partition := buildRuntimeBlockPartition P packing.val.index arcs.val.val arcs.val.property
  have hn : nodes≤4*G.n := by
    have hc := Fintype.card_congr packing.val.index
    simp only [Fintype.card_fin] at hc
    change packing.val.arrays.inverse.size≤_
    rw [←hc]
    exact P.card_stateVertex_le
  have hnR : (nodes : ℝ)≤4*(G.n : ℝ) := by exact_mod_cast hn
  have hp := buildDenseStatePacking_cost P tables.coordinate tables.coordinate_eq tables.native tables.native_eq
  change packing.cost≤60*G.n at hp
  have hpR : (packing.cost : ℝ)≤60*(G.n : ℝ) := by exact_mod_cast hp
  have hf := buildDensePhysical_cost P packing.val
  change physical.cost=4*nodes at hf
  have hfR : (physical.cost : ℝ)=4*(nodes : ℝ) := by exact_mod_cast hf
  have ha := enumerateStoredStateArcs_cost P tables
  change arcs.cost≤10564*G.m+81*G.n at ha
  have haR : (arcs.cost : ℝ)≤10564*(G.m : ℝ)+81*(G.n : ℝ) := by exact_mod_cast ha
  have hl := enumerateStoredStateArcs_length_tight P tables
  change arcs.val.val.length≤8*G.m+2*G.n at hl
  have hlR : (arcs.val.val.length : ℝ)≤8*(G.m : ℝ)+2*(G.n : ℝ) := by exact_mod_cast hl
  have hb := buildRuntimeBlockPartition_cost P packing.val.index arcs.val.val arcs.val.property
  change (partition.cost : ℝ)≤115*(arcs.val.val.length : ℝ)+13*(nodes : ℝ)+110*(nodes : ℝ)*tau nodes at hb
  have hprod : (nodes : ℝ)*tau nodes≤4*(G.n : ℝ)*tau (4*G.n) := by
    calc
      _ ≤ (nodes : ℝ)*tau (4*G.n) :=
        mul_le_mul_of_nonneg_left (tau_mono hn) (Nat.cast_nonneg nodes)
      _ ≤ _ := mul_le_mul_of_nonneg_right hnR ((by norm_num : (0 : ℝ)≤2).trans (tau_ge_two _))
  have hs : (prepareRuntimeRadialGraph P tables).cost=packing.cost+physical.cost+arcs.cost+partition.cost := by
    simp only [prepareRuntimeRadialGraph,Comp.cost,List.length_append]
    rfl
  rw [hs]
  push_cast
  nlinarith only [hpR,hfR,haR,hlR,hb,hnR,hprod]

end SSSP.Local
