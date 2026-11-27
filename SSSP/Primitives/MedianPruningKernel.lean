import SSSP.Primitives.SearchSelect

/-! Actual record partitioning for median-guided monotone threshold tests. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

abbrev MedianRecord (n : ℕ) :=ℝ×Fin n

noncomputable def copyMedianKeys {n : ℕ} : List (MedianRecord n) →Comp (List ℝ)
  | [] =>Comp.pure []
  | record::rest =>Comp.bind (Comp.emit .arrayRead record.1) fun value =>
      Comp.bind (copyMedianKeys rest) fun tail =>Comp.emit .arrayWrite (value::tail)

@[simp] theorem copyMedianKeys_val {n : ℕ} (records : List (MedianRecord n)) :
    (copyMedianKeys records).val=records.map Prod.fst := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>simp only [copyMedianKeys,Comp.bind_val',Comp.emit_val,List.map_cons,ih]

@[simp] theorem copyMedianKeys_cost {n : ℕ} (records : List (MedianRecord n)) :
    (copyMedianKeys records).cost=2*records.length := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>simp only [copyMedianKeys,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      List.length_cons,ih];omega

noncomputable def splitMedianRecords {n : ℕ} (pivot : ℝ) (keepLess : Bool) :
    List (MedianRecord n) →Comp (List (MedianRecord n)×List (MedianRecord n))
  | [] =>Comp.pure ([],[])
  | record::rest =>
    Comp.bind (Comp.emit .arrayRead record.1) fun value =>
    Comp.bind (Comp.emit .branch keepLess) fun left =>
    Comp.bind (if left then Comp.realLt value pivot else Comp.realLt pivot value) fun keep =>
    Comp.bind (Comp.emit .branch keep) fun keep =>
    Comp.bind (splitMedianRecords pivot keepLess rest) fun tail =>
      if keep then Comp.emitN .arrayWrite 2 (record::tail.1,tail.2)
      else Comp.emitN .arrayWrite 2 (tail.1,record::tail.2)

noncomputable def medianKeep (pivot : ℝ) (keepLess : Bool) (value : ℝ) : Bool :=
  if keepLess then decide (value<pivot) else decide (pivot<value)

@[simp] theorem splitMedianRecords_val {n : ℕ} (pivot : ℝ) (keepLess : Bool)
    (records : List (MedianRecord n)) :
    (splitMedianRecords pivot keepLess records).val=
      (records.filter (fun r =>medianKeep pivot keepLess r.1),
       records.filter (fun r =>!(medianKeep pivot keepLess r.1))) := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>
    simp only [splitMedianRecords,Comp.bind_val',Comp.emit_val,ih,List.filter_cons]
    cases keepLess <;> by_cases h : record.1<pivot <;> by_cases h' : pivot<record.1 <;>
      simp [medianKeep,Comp.bind_val',Comp.emit_val,Comp.emitN_val,Comp.realLt,h,h']

@[simp] theorem splitMedianRecords_cost {n : ℕ} (pivot : ℝ) (keepLess : Bool)
    (records : List (MedianRecord n)) :
    (splitMedianRecords pivot keepLess records).cost=6*records.length := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>
    have hc : (if keepLess then Comp.realLt record.1 pivot else Comp.realLt pivot record.1).cost=1 :=by
      cases keepLess <;> exact Comp.realLt_cost _ _
    have hw : ∀keep : Bool,∀tail : List (MedianRecord n)×List (MedianRecord n),
        (if keep then Comp.emitN .arrayWrite 2 (record::tail.1,tail.2)
          else Comp.emitN .arrayWrite 2 (tail.1,record::tail.2)).cost=2 :=by
      intro keep tail
      cases keep <;> exact Comp.emitN_cost _ _ _
    simp only [splitMedianRecords,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,hc,hw,List.length_cons]
    omega

 theorem splitMedianRecords_total {n : ℕ} (pivot : ℝ) (keepLess : Bool)
    (records : List (MedianRecord n)) :
    (splitMedianRecords pivot keepLess records).val.1.length+
      (splitMedianRecords pivot keepLess records).val.2.length=records.length := by
  rw [splitMedianRecords_val]
  exact (List.length_eq_length_filter_add (fun r : MedianRecord n =>medianKeep pivot keepLess r.1)).symm

 theorem splitMedianRecords_half {n : ℕ} (records : List (MedianRecord n))
    (pivot : ℝ) (hp : IsOrderStatistic (records.map Prod.fst) (records.length/2) pivot)
    (keepLess : Bool) :
    (splitMedianRecords pivot keepLess records).val.1.length≤records.length/2 := by
  have hl : (records.filter (fun r =>decide (r.1<pivot))).length≤records.length/2 :=by
    have hh:=hp.2.1
    rwa [List.filter_map,List.length_map] at hh
  have hle : records.length/2<(records.filter (fun r =>decide (r.1≤pivot))).length :=by
    have hh:=hp.2.2
    rwa [List.filter_map,List.length_map] at hh
  have hsum:=List.length_eq_length_filter_add (l:=records) (fun r =>decide (r.1≤pivot))
  have hneg : (records.filter (fun r =>!(decide (r.1≤pivot)))).length=
      (records.filter (fun r =>decide (pivot<r.1))).length :=by
    congr 1
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    simp
  rw [hneg] at hsum
  rw [splitMedianRecords_val]
  cases keepLess with
  | true =>exact hl
  | false =>
    change (records.filter (fun r =>decide (pivot<r.1))).length≤_
    omega

noncomputable def tagMedianDiscard {n : ℕ} (flag : Bool) :
    List (MedianRecord n) →List (Fin n×Bool) →Comp (List (Fin n×Bool))
  | [],tail =>Comp.pure tail
  | record::rest,tail =>
    Comp.bind (Comp.emit .arrayRead record.2) fun id =>
    Comp.bind (tagMedianDiscard flag rest tail) fun next =>
    Comp.bind (Comp.emitN .arrayWrite 2 (id,flag)) fun entry =>Comp.emit .arrayWrite (entry::next)

@[simp] theorem tagMedianDiscard_val {n : ℕ} (flag : Bool) (records : List (MedianRecord n))
    (tail : List (Fin n×Bool)) :
    (tagMedianDiscard flag records tail).val=records.map (fun r =>(r.2,flag))++tail := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>simp only [tagMedianDiscard,Comp.bind_val',Comp.emit_val,Comp.emitN_val,
      ih,List.map_cons,List.cons_append]

@[simp] theorem tagMedianDiscard_cost {n : ℕ} (flag : Bool) (records : List (MedianRecord n))
    (tail : List (Fin n×Bool)) : (tagMedianDiscard flag records tail).cost=4*records.length := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>simp only [tagMedianDiscard,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      Comp.emitN_cost,Comp.emitN_val,ih,List.length_cons];omega

end SSSP.Primitives
