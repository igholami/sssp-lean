import SSSP.Local.RecordedJoinForest
import SSSP.Local.ForestGridClassification
import SSSP.Local.GridWidthBounds
import SSSP.Primitives.KruskalMergeLeaves

/-! A doubling grid and classification array computed from the returned merge
forest's actual record weights and stored heights. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem RecordedJoinForest.height_origin {n : ℕ} (output : RecordedJoinForest n)
    (u : Fin (n+(sortLocalJoinRecords output.records).val.length)) :
    output.merges.height u=0 ∨ ∃r∈output.records,output.merges.height u=r.2.2 := by
  rw [output.merges_eq]
  let sorted := (sortLocalJoinRecords output.records).val
  change (buildKruskalMerges (buildEnumeratedKruskalLeaves sorted).val (enumerateKruskalEvents sorted).val).val.height u=0 ∨ _
  have h := buildKruskalMerges_height_origin (buildEnumeratedKruskalLeaves sorted).val (enumerateKruskalEvents sorted).val u
  rcases h with h|⟨event,he,hw⟩
  · exact Or.inl h
  · right
    have hm : (event.src,event.dst,event.weight)∈sorted := by
      have hh : (event.src,event.dst,event.weight)∈(enumerateKruskalEvents sorted).val.map
          (fun e=>(e.src,e.dst,e.weight)) := List.mem_map.mpr ⟨event,he,rfl⟩
      simpa only [enumerateKruskalEvents_records] using hh
    have hm' : (event.src,event.dst,event.weight)∈output.records :=
      (SSSP.Routing.mergeSortComp_perm (fun r : LocalJoinRecord n=>r.2.2) output.records).mem_iff.mp hm
    exact ⟨(event.src,event.dst,event.weight),hm',hw⟩

noncomputable def positiveJoinWeightIntervals {n : ℕ} : List (LocalJoinRecord n) → Comp (List (ℝ×ℝ))
  | [] => Comp.pure []
  | r::rest => Comp.bind (Comp.emit .arrayRead r.2.2) fun weight =>
      Comp.bind (Comp.realLt 0 weight) fun positive =>
      Comp.bind (Comp.emit .branch positive) fun positive =>
      Comp.bind (positiveJoinWeightIntervals rest) fun tail =>
        if positive then Comp.bind (Comp.emit .realCopy weight) fun upper =>
          Comp.emit .arrayWrite ((weight,upper)::tail)
        else Comp.pure tail

 theorem positiveJoinWeightIntervals_val {n : ℕ} (records : List (LocalJoinRecord n)) :
    (positiveJoinWeightIntervals records).val=records.filterMap (fun r=>
      if 0<r.2.2 then some (r.2.2,r.2.2) else none) := by
  induction records with
  | nil => rfl
  | cons r rest ih =>
    simp only [positiveJoinWeightIntervals,Comp.bind_val',Comp.emit_val,Comp.realLt,ih,List.filterMap_cons]
    by_cases hp : 0<r.2.2 <;> simp [hp,Comp.bind_val',Comp.emit_val,Comp.pure_val]

 theorem positiveJoinWeightIntervals_cost {n : ℕ} (records : List (LocalJoinRecord n)) :
    (positiveJoinWeightIntervals records).cost≤5*records.length := by
  induction records with
  | nil => rfl
  | cons r rest ih =>
    simp only [positiveJoinWeightIntervals,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLt]
    by_cases hp : 0<r.2.2 <;> simp [hp,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

 theorem positiveJoinWeightIntervals_mem {n : ℕ} (records : List (LocalJoinRecord n)) (p : ℝ×ℝ) :
    p∈(positiveJoinWeightIntervals records).val ↔ ∃r∈records,0<r.2.2 ∧ p=(r.2.2,r.2.2) := by
  rw [positiveJoinWeightIntervals_val,List.mem_filterMap]
  constructor
  · rintro ⟨r,hr,hp⟩
    by_cases h : 0<r.2.2
    · simp only [h,if_pos,Option.some.injEq] at hp
      exact ⟨r,hr,h,hp.symm⟩
    · simp [h] at hp
  · rintro ⟨r,hr,hp,rfl⟩
    exact ⟨r,hr,by simp [hp]⟩

 theorem positiveJoinWeightIntervals_pos {n : ℕ} (records : List (LocalJoinRecord n)) :
    ∀p∈(positiveJoinWeightIntervals records).val,0<p.1 ∧ p.1≤p.2 := by
  intro p hp
  obtain ⟨r,_,hr,rfl⟩ := (positiveJoinWeightIntervals_mem records p).mp hp
  exact ⟨hr,le_rfl⟩

 theorem positiveJoinWeightIntervals_width {n : ℕ} (records : List (LocalJoinRecord n)) :
    ∀p∈(positiveJoinWeightIntervals records).val,p.2≤p.1*(2:ℝ)^0 := by
  intro p hp
  obtain ⟨r,_,_,rfl⟩ := (positiveJoinWeightIntervals_mem records p).mp hp
  simp

structure GriddedJoinForest (n : ℕ) where
  source : RecordedJoinForest n
  grid : DoublingGrid
  classes : Fin (n+(sortLocalJoinRecords source.records).val.length) → Option ℕ
  positive_class : ∀u,0<source.merges.height u → ∃i : Fin grid.len,
    classes u=some i.val ∧ grid.base i≤source.merges.height u ∧ source.merges.height u<2*grid.base i
  zero_none : ∀u,source.merges.height u=0 → classes u=none

noncomputable def gridRecordedJoinForest {n : ℕ} (source : Comp (RecordedJoinForest n)) :
    Comp (GriddedJoinForest n) := by
  let intervals := positiveJoinWeightIntervals source.val.records
  let grid := buildUniformWidthGrid 0 intervals.val (positiveJoinWeightIntervals_pos source.val.records)
    (positiveJoinWeightIntervals_width source.val.records)
  let classes := buildForestHeightClasses grid.val.val source.val.merges.height
  have hcoverage : ∀u,0<source.val.merges.height u → ∃i : Fin grid.val.val.len,
      grid.val.val.base i≤source.val.merges.height u ∧ source.val.merges.height u<2*grid.val.val.base i := by
    intro u hp
    rcases source.val.height_origin u with hz|⟨r,hr,hw⟩
    · exact False.elim ((ne_of_gt hp) hz)
    · have hi : (r.2.2,r.2.2)∈intervals.val :=
        (positiveJoinWeightIntervals_mem source.val.records _).mpr ⟨r,hr,hw ▸ hp,rfl⟩
      exact grid.val.property _ hi _ hw.ge hw.le
  let output : GriddedJoinForest n := {
    source := source.val
    grid := grid.val.val
    classes := classes.val
    positive_class := by
      intro u hp
      obtain ⟨i,hx,hu⟩ := hcoverage u hp
      exact ⟨i,buildForestHeightClasses_correct _ _ u i hp hx hu,hx,hu⟩
    zero_none := by
      intro u hz
      rw [buildForestHeightClasses_val,hz]
      simp
  }
  exact ⟨output,source.trace++intervals.trace++grid.trace++classes.trace⟩

end SSSP.Local
