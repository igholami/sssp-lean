import SSSP.Primitives.BucketConstruction
import SSSP.Primitives.WeightedAdjacency

/-! Cross-block buckets built directly from numeric weighted edge rows.
Each endpoint and block lookup is read, the equality test is charged, and
retained fields are copied. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical
abbrev NumericWeightedRow (n : ℕ) := Fin n × Fin n × ℝ

def numericCrossRecord {n k : ℕ} (block : Fin n → Fin k) (row : NumericWeightedRow n) :
    Option (Fin k × NumericWeightedRow n) :=
  if block row.1=block row.2.1 then none else some (block row.1,row)

noncomputable def readNumericCrossRecords {n k : ℕ} (block : Fin n → Fin k) :
    List (NumericWeightedRow n) → Comp (List (Fin k × NumericWeightedRow n))
  | [] => Comp.pure []
  | row::rest =>
    Comp.bind (Comp.emitN .arrayRead 3 row) fun fields =>
    Comp.bind (Comp.emit .arrayRead (block fields.1)) fun source =>
    Comp.bind (Comp.emit .arrayRead (block fields.2.1)) fun target =>
    Comp.bind (Comp.emit .wordCmp (decide (source=target))) fun same =>
    Comp.bind (Comp.emit .branch same) fun skip =>
    Comp.bind (readNumericCrossRecords block rest) fun tail =>
      if skip then Comp.pure tail else Comp.emitN .arrayWrite 4 ((source,fields)::tail)

@[simp] theorem readNumericCrossRecords_val {n k : ℕ} (block : Fin n → Fin k)
    (rows : List (NumericWeightedRow n)) :
    (readNumericCrossRecords block rows).val=rows.filterMap (numericCrossRecord block) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [readNumericCrossRecords,Comp.bind_val',Comp.emitN_val,Comp.emit_val,ih,List.filterMap_cons,
      numericCrossRecord]
    by_cases h : block row.1=block row.2.1 <;> simp only [h,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,Comp.pure_val,Comp.emitN_val]

 theorem readNumericCrossRecords_cost {n k : ℕ} (block : Fin n → Fin k)
    (rows : List (NumericWeightedRow n)) :
    (readNumericCrossRecords block rows).cost ≤ 11*rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [readNumericCrossRecords,Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,Comp.emitN_val,
      Comp.emit_val,List.length_cons]
    by_cases h : block row.1=block row.2.1 <;>
      simp only [h,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,Comp.pure_cost,Comp.emitN_cost] <;> omega

noncomputable def buildNumericBlockCrossEdges {n k : ℕ} (block : Fin n → Fin k)
    (rows : List (NumericWeightedRow n)) : Comp (Fin k → List (NumericWeightedRow n)) :=
  Comp.bind (readNumericCrossRecords block rows) fun records => buildBuckets Prod.fst Prod.snd records

 theorem buildNumericBlockCrossEdges_cost {n k : ℕ} (block : Fin n → Fin k)
    (rows : List (NumericWeightedRow n)) :
    (buildNumericBlockCrossEdges block rows).cost ≤ k+15*rows.length := by
  have hc := readNumericCrossRecords_cost block rows
  have hl : (readNumericCrossRecords block rows).val.length ≤ rows.length := by
    rw [readNumericCrossRecords_val]; exact List.length_filterMap_le _ _
  rw [buildNumericBlockCrossEdges,Comp.bind_cost',buildBuckets_cost]
  omega

 theorem buildNumericBlockCrossEdges_mem {n k : ℕ} (block : Fin n → Fin k)
    (rows : List (NumericWeightedRow n)) (B : Fin k) (u v : Fin n) (w : ℝ) :
    (u,v,w)∈(buildNumericBlockCrossEdges block rows).val B ↔
      block u=B ∧ block v≠B ∧ (u,v,w)∈rows := by
  rw [buildNumericBlockCrossEdges,Comp.bind_val',buildBuckets_mem,readNumericCrossRecords_val]
  constructor
  · rintro ⟨record,hr,hB,hpayload⟩
    obtain ⟨row,hm,he⟩ := List.mem_filterMap.mp hr
    unfold numericCrossRecord at he
    split at he
    · cases he
    · rename_i hne
      have heq := Option.some.inj he
      subst record
      have hrow : row=(u,v,w) := hpayload
      subst row
      exact ⟨hB,fun h => hne (hB.trans h.symm),hm⟩
  · rintro ⟨hu,hv,hm⟩
    refine ⟨(block u,u,v,w),List.mem_filterMap.mpr ⟨(u,v,w),hm,?_⟩,hu,rfl⟩
    simp only [numericCrossRecord]
    exact if_neg (fun h => hv (h.symm.trans hu))
theorem buildNumericBlockCrossEdges_size {n k : ℕ} (block : Fin n → Fin k)
    (rows : List (NumericWeightedRow n)) :
    (∑B : Fin k,((buildNumericBlockCrossEdges block rows).val B).length) ≤ rows.length := by
  change (∑B : Fin k,((buildBuckets Prod.fst Prod.snd (readNumericCrossRecords block rows).val).val B).length) ≤ _
  simp_rw [buildBuckets_val]
  rw [bucket_sum_length,readNumericCrossRecords_val]
  exact List.length_filterMap_le _ _

end SSSP.Outer
