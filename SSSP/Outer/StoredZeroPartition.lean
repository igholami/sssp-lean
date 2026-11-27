import SSSP.Outer.StoredZeroComponents
import SSSP.Outer.LinearZeroComponents
import SSSP.Outer.ZeroProjectionConstruction
import SSSP.Primitives.PackedVertexEquiv

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

def filterStoredVisited {n : ℕ} (visited : Fin n → Bool) : List (Fin n) → Comp (List (Fin n))
  | [] => Comp.pure []
  | v::rest =>
    Comp.bind (Comp.emit .arrayRead (visited v)) fun keep =>
    Comp.bind (Comp.emit .branch keep) fun keep =>
    Comp.bind (filterStoredVisited visited rest) fun tail =>
      if keep then Comp.emit .arrayWrite (v::tail) else Comp.pure tail

theorem filterStoredVisited_val {n : ℕ} (visited : Fin n → Bool) (vs : List (Fin n)) :
    (filterStoredVisited visited vs).val=vs.filter visited := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [filterStoredVisited,Comp.bind_val',Comp.emit_val,List.filter_cons]
    cases visited v <;> simp only [Bool.false_eq_true,↓reduceIte,Comp.emit_val,Comp.pure_val,ih]

theorem filterStoredVisited_cost {n : ℕ} (visited : Fin n → Bool) (vs : List (Fin n)) :
    (filterStoredVisited visited vs).cost≤3*vs.length := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [filterStoredVisited,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost]
    cases visited v <;> simp only [Bool.false_eq_true,↓reduceIte,Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

structure StoredZeroPartition (G : Multigraph) (s : Fin G.n) where
  size : ℕ
  source : Fin size
  projection : Fin G.n → Option (Fin size)
  representative : Fin size → Fin G.n
  size_le : size≤G.n
  source_eq : projection s=some source
  representative_eq : ∀c,projection (representative c)=some c
  present_iff : ∀v,(projection v).isSome ↔ G.Reachable s v
  same_iff : ∀u v,G.Reachable s u → G.Reachable s v →
    (projection u=projection v ↔ SameZeroComp G u v)

noncomputable def buildStoredZeroPartition (G : Multigraph) (s : Fin G.n) : Comp (StoredZeroPartition G s) := by
  let reach := multigraphBFS G s
  let zeros := buildLinearStoredZeroComponents G
  let representatives := filterStoredVisited reach.val.visited zeros.val.representatives
  have hreach : ∀v,reach.val.visited v=true ↔ G.Reachable s v := (multigraphBFS_correct G s).1
  have hreps : ∀v,v∈representatives.val ↔ zeros.val.representative v=v ∧ G.Reachable s v := by
    intro v
    rw [filterStoredVisited_val,List.mem_filter,zeros.val.member_iff,hreach]
  have hnd : representatives.val.Nodup := by
    rw [filterStoredVisited_val]
    exact zeros.val.nodup.filter _
  have hrep : ∀v,reach.val.visited v=true → zeros.val.representative v∈representatives.val := by
    intro v hv
    apply (hreps _).mpr
    constructor
    · exact (zeros.val.member_iff _).mp (zeros.val.representative_mem v)
    · obtain ⟨p,_⟩ := exists_zero_walk_of_sameZeroComp G (zeros.val.related v)
      exact G.reachable_trans ((hreach v).mp hv) ⟨p⟩
  let packing := packVertices representatives.val hnd
  let dense := packing.val.equivSubtype hnd
  let projection := buildStoredZeroProjection reach.val.visited zeros.val.representative representatives.val packing.val hrep
  have hprojection : ∀v,projection.val v=
      if hv : reach.val.visited v=true then some (dense ⟨zeros.val.representative v,hrep v hv⟩) else none := by
    intro v
    exact buildStoredZeroProjection_val reach.val.visited zeros.val.representative representatives.val packing.val hrep v
  let rep : Fin packing.val.inverse.size → Fin G.n := fun c => (dense.symm c).val
  have hrep_mem : ∀c,rep c∈representatives.val := fun c => (dense.symm c).property
  have hrep_reach : ∀c,reach.val.visited (rep c)=true := fun c =>
    (hreach _).mpr ((hreps _).mp (hrep_mem c)).2
  have hroundtrip : ∀c,projection.val (rep c)=some c := by
    intro c
    rw [hprojection,dif_pos (hrep_reach c)]
    congr 1
    calc dense ⟨zeros.val.representative (rep c),hrep _ (hrep_reach c)⟩ = dense (dense.symm c) := by
           apply congrArg dense
           exact Subtype.ext ((hreps _).mp (hrep_mem c)).1
         _ = c := dense.apply_symm_apply c
  have hs : reach.val.visited s=true := (hreach s).mpr (G.reachable_refl s)
  let sourceRun := Comp.emit .arrayRead (dense ⟨zeros.val.representative s,hrep s hs⟩)
  have hsize : packing.val.inverse.size=representatives.val.length := by
    simpa only [Array.length_toList] using congrArg List.length packing.val.inverse_eq
  have hsame : ∀u v,G.Reachable s u → G.Reachable s v →
      (projection.val u=projection.val v ↔ SameZeroComp G u v) := by
    intro u v hu hv
    rw [hprojection,hprojection,dif_pos ((hreach u).mpr hu),dif_pos ((hreach v).mpr hv),Option.some.injEq]
    constructor
    · intro h
      exact (zeros.val.same_iff u v).mp (congrArg Subtype.val (dense.injective h))
    · intro h
      exact congrArg dense (Subtype.ext ((zeros.val.same_iff u v).mpr h))
  exact {
    val := {
      size := packing.val.inverse.size
      source := sourceRun.val
      projection := projection.val
      representative := rep
      size_le := hsize.le.trans (by simpa only [Fintype.card_fin] using hnd.length_le_card)
      source_eq := by rw [hprojection,dif_pos hs];rfl
      representative_eq := hroundtrip
      present_iff := by
        intro v
        rw [hprojection]
        by_cases hv : reach.val.visited v=true
        · simp only [dif_pos hv,Option.isSome_some,true_iff];exact (hreach v).mp hv
        · simp only [dif_neg hv,Option.isSome_none,Bool.false_eq_true,false_iff]
          exact fun h => hv ((hreach v).mpr h)
      same_iff := hsame }
    trace := reach.trace++zeros.trace++representatives.trace++packing.trace++projection.trace++sourceRun.trace }

theorem buildStoredZeroPartition_cost (G : Multigraph) (s : Fin G.n) :
    ((buildStoredZeroPartition G s).cost : ℝ) ≤
      23*(G.n : ℝ)+134*(G.m : ℝ)+120*(G.n : ℝ)*tau G.n+3 := by
  let reach := multigraphBFS G s
  let zeros := buildLinearStoredZeroComponents G
  let reps := filterStoredVisited reach.val.visited zeros.val.representatives
  have hn : 1≤G.n := by have := s.isLt;omega
  have hz := buildLinearStoredZeroComponents_cost_compat G hn
  have hb : ((multigraphBFS G s).cost : ℝ)≤8*(G.n : ℝ)+10*(G.m : ℝ)+2 := by
    exact_mod_cast multigraphBFS_cost_le G s
  have hrlen : zeros.val.representatives.length≤G.n := by
    simpa only [Fintype.card_fin] using zeros.val.nodup.length_le_card
  have hplen : reps.val.length≤G.n := by
    rw [filterStoredVisited_val]
    exact (List.length_filter_le _ _).trans hrlen
  have hf : (reps.cost : ℝ)≤3*(G.n : ℝ) := by
    have h := (filterStoredVisited_cost reach.val.visited zeros.val.representatives).trans
      (Nat.mul_le_mul_left 3 hrlen)
    exact_mod_cast h
  have hp : ∀hnd : reps.val.Nodup, ((packVertices reps.val hnd).cost : ℝ)≤6*(G.n : ℝ) := by
    intro hnd
    have h : (packVertices reps.val hnd).cost≤6*G.n := by rw [packVertices_cost];omega
    exact_mod_cast h
  have hq : ∀(packed : PackedVertexData reps.val)
      (present : ∀v,reach.val.visited v=true → zeros.val.representative v∈reps.val),
      ((buildStoredZeroProjection reach.val.visited zeros.val.representative reps.val packed present).cost : ℝ)≤6*(G.n : ℝ) := by
    intro packed present
    exact_mod_cast buildStoredZeroProjection_cost reach.val.visited zeros.val.representative reps.val packed present
  have hnd : reps.val.Nodup := by
    rw [filterStoredVisited_val]
    exact zeros.val.nodup.filter _
  have hreach : ∀v,reach.val.visited v=true ↔ G.Reachable s v := (multigraphBFS_correct G s).1
  have hreps : ∀v,v∈reps.val ↔ zeros.val.representative v=v ∧ G.Reachable s v := by
    intro v
    rw [filterStoredVisited_val,List.mem_filter,zeros.val.member_iff,hreach]
  have hrep : ∀v,reach.val.visited v=true → zeros.val.representative v∈reps.val := by
    intro v hv
    apply (hreps _).mpr
    constructor
    · exact (zeros.val.member_iff _).mp (zeros.val.representative_mem v)
    · obtain ⟨p,_⟩ := exists_zero_walk_of_sameZeroComp G (zeros.val.related v)
      exact G.reachable_trans ((hreach v).mp hv) ⟨p⟩
  let packed := packVertices reps.val hnd
  let projection := buildStoredZeroProjection reach.val.visited zeros.val.representative reps.val packed.val hrep
  have hs : ((buildStoredZeroPartition G s).cost : ℝ) =
      (reach.cost : ℝ)+(zeros.cost : ℝ)+(reps.cost : ℝ)+(packed.cost : ℝ)+(projection.cost : ℝ)+1 := by
    unfold buildStoredZeroPartition
    dsimp only [reach,zeros,reps,packed,projection]
    simp only [Comp.cost,List.length_append,Nat.cast_add,Comp.emit,List.length_singleton,Nat.cast_one] <;> ring
  have hpR := hp hnd
  have hqR := hq packed.val hrep
  rw [hs]
  nlinarith

end SSSP.Outer
