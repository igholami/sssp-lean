import SSSP.Routing.StoredSampleRecords
import SSSP.Routing.BandQuotients

/-! Actual retained-weight cursors for the monotone quotient sweep. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def dropStoredBelow (G : PivotGraph) (exponent : ℕ) (lower : ℝ) :
    List (SampledEdgeRecord G) → Comp (List (SampledEdgeRecord G))
  | [] =>Comp.pure []
  | record::rest =>Comp.bind (Comp.emit .arrayRead record.weight) fun weight =>
    Comp.bind (Comp.doubleReal exponent weight) fun scaled =>
    Comp.bind (Comp.realLt scaled lower) fun light =>
      if light then dropStoredBelow G exponent lower rest else Comp.pure (record::rest)

noncomputable def takeStoredUpTo (G : PivotGraph) (upper : ℝ) :
    List (SampledEdgeRecord G) → Comp (List (SampledEdgeRecord G))
  | [] =>Comp.pure []
  | record::rest =>Comp.bind (Comp.emit .arrayRead record.weight) fun weight =>
    Comp.bind (Comp.realLe weight upper) fun fits =>
      if fits then Comp.bind (takeStoredUpTo G upper rest) fun tail =>
        Comp.emit .arrayWrite (record::tail)
      else Comp.pure []

 theorem dropStoredBelow_reference (G : PivotGraph) (exponent : ℕ) (lower : ℝ)
    (weight : Sym2 (Fin G.t) → ℝ) (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    ((dropStoredBelow G exponent lower records).val.map fun e =>(e.source,e.target))=
      (dropBelow weight exponent lower (records.map fun e =>(e.source,e.target))).val := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    simp only [dropStoredBelow,dropBelow,Comp.bind_val',Comp.emit_val,Comp.doubleReal_val,
      Comp.realLt,Comp.emit_val,List.map_cons,hw]
    by_cases h : (2:ℝ)^exponent*weight s(record.source,record.target)<lower <;>
      simp [h,ih hr]

 theorem takeStoredUpTo_reference (G : PivotGraph) (upper : ℝ)
    (weight : Sym2 (Fin G.t) → ℝ) (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    ((takeStoredUpTo G upper records).val.map fun e =>(e.source,e.target))=
      (takeUpTo weight upper (records.map fun e =>(e.source,e.target))).val := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    simp only [takeStoredUpTo,takeUpTo,Comp.bind_val',Comp.emit_val,
      Comp.realLe,Comp.emit_val,List.map_cons,hw]
    by_cases h : weight s(record.source,record.target)≤upper <;>
      simp [h,Comp.bind_val',ih hr]

 theorem dropStoredBelow_cost (G : PivotGraph) (exponent : ℕ) (lower : ℝ)
    (weight : Sym2 (Fin G.t) → ℝ) (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    (dropStoredBelow G exponent lower records).cost≤
      2*(dropBelow weight exponent lower (records.map fun e =>(e.source,e.target))).cost := by
  induction records with
  | nil =>simp [dropStoredBelow,dropBelow]
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    simp only [dropStoredBelow,dropBelow,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      Comp.doubleReal_cost,Comp.doubleReal_val,Comp.realLt_cost,Comp.realLt,Comp.emit_val,List.map_cons,hw]
    have hcost := ih hr
    by_cases h : (2:ℝ)^exponent*weight s(record.source,record.target)<lower <;>
      simp [h] <;> omega

 theorem takeStoredUpTo_cost (G : PivotGraph) (upper : ℝ)
    (weight : Sym2 (Fin G.t) → ℝ) (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    (takeStoredUpTo G upper records).cost≤
      2*(takeUpTo weight upper (records.map fun e =>(e.source,e.target))).cost := by
  induction records with
  | nil =>simp [takeStoredUpTo,takeUpTo]
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    simp only [takeStoredUpTo,takeUpTo,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      Comp.realLe_cost,Comp.realLe,Comp.emit_val,List.map_cons,hw]
    have hcost := ih hr
    by_cases h : weight s(record.source,record.target)≤upper <;>
      simp [h,Comp.bind_cost'] <;> omega
end SSSP.Routing
