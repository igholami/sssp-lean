import SSSP.Routing.StoredSampleRecords

/-! Sort the actual retained real fields. A proof-only attached list relates
this execution to sorting its endpoint projection. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem mergeComp_map_weights {α β : Type} (project : α → β) (leftKey : α → ℝ)
    (rightKey : β → ℝ) (keys : ∀x,leftKey x=rightKey (project x)) :
    ∀left right : List α,
      ((mergeComp leftKey left right).val.map project)=
        (mergeComp rightKey (left.map project) (right.map project)).val := by
  intro left
  induction left with
  | nil =>intro right;simp [mergeComp]
  | cons x left ih =>
    intro right
    induction right with
    | nil =>simp [mergeComp]
    | cons y right ihr =>
      simp only [mergeComp,Comp.bind_val',Comp.realLe,Comp.emit_val,List.map_cons,keys]
      by_cases h : rightKey (project x)≤rightKey (project y)
      · simp [h,Comp.bind_val',ih (y::right)]
      · simp [h,Comp.bind_val',ihr]

 theorem mergeSortAux_map_weights {α β : Type} (project : α → β) (leftKey : α → ℝ)
    (rightKey : β → ℝ) (keys : ∀x,leftKey x=rightKey (project x)) :
    ∀fuel (values : List α),
      ((mergeSortAux leftKey fuel values).val.map project)=
        (mergeSortAux rightKey fuel (values.map project)).val := by
  intro fuel
  induction fuel with
  | zero =>intro values;rfl
  | succ fuel ih =>
    intro values
    simp only [mergeSortAux,List.length_map]
    by_cases h : values.length≤1
    · simp [h]
    · simp only [h,↓reduceIte,Comp.bind_val',Comp.emitN_val]
      rw [mergeComp_map_weights project leftKey rightKey keys,ih,ih]
      simp only [List.map_take,List.map_drop]

 theorem mergeSortComp_map_weights {α β : Type} (project : α → β) (leftKey : α → ℝ)
    (rightKey : β → ℝ) (keys : ∀x,leftKey x=rightKey (project x)) (values : List α) :
    ((mergeSortComp leftKey values).val.map project)=
      (mergeSortComp rightKey (values.map project)).val := by
  unfold mergeSortComp
  rw [List.length_map]
  exact mergeSortAux_map_weights project leftKey rightKey keys _ values

noncomputable def sortStoredSampleRecords (G : PivotGraph) (records : List (SampledEdgeRecord G)) :
    Comp (List (SampledEdgeRecord G)) := mergeSortComp SampledEdgeRecord.weight records

 theorem sortStoredSampleRecords_reference (G : PivotGraph) (weight : Sym2 (Fin G.t) → ℝ)
    (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    ((sortStoredSampleRecords G records).val.map fun r =>(r.source,r.target))=
      (mergeSortComp (fun p : Fin G.t × Fin G.t =>weight s(p.1,p.2))
        (records.map fun r =>(r.source,r.target))).val := by
  let certified := records.attach
  let fields : {r //r∈records} → Fin G.t × Fin G.t := fun r =>(r.val.source,r.val.target)
  have raw := mergeSortComp_map_weights Subtype.val (fun r : {r //r∈records} =>r.val.weight)
    SampledEdgeRecord.weight (fun _=>rfl) certified
  have pairs := mergeSortComp_map_weights fields (fun r : {r //r∈records} =>r.val.weight)
    (fun p : Fin G.t × Fin G.t =>weight s(p.1,p.2)) (fun r =>correct r.val r.property) certified
  have input : certified.map Subtype.val=records := by simp [certified]
  have pairInput : certified.map fields=records.map (fun r =>(r.source,r.target)) := by
    change certified.map ((fun r : SampledEdgeRecord G =>(r.source,r.target)) ∘ Subtype.val)=_
    rw [←List.map_map,input]
  rw [input] at raw
  rw [pairInput] at pairs
  unfold sortStoredSampleRecords
  rw [←raw,List.map_map]
  exact pairs

 theorem sortStoredSampleRecords_cost (G : PivotGraph) (records : List (SampledEdgeRecord G)) :
    (sortStoredSampleRecords G records).cost≤3*Nat.clog 2 (records.length+2)*records.length :=
  mergeSortComp_cost_le _ records

 theorem sortStoredSampleRecords_perm (G : PivotGraph) (records : List (SampledEdgeRecord G)) :
    (sortStoredSampleRecords G records).val.Perm records := mergeSortComp_perm _ records

 theorem sortStoredSampleRecords_sorted (G : PivotGraph) (records : List (SampledEdgeRecord G)) :
    (sortStoredSampleRecords G records).val.Pairwise (fun e f =>e.weight≤f.weight) :=
  mergeSortComp_sorted _ records
end SSSP.Routing
