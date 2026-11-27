import SSSP.Outer.WitnessedSeedReduction

/-! Per-block minima of returned threshold registers, retaining the actual state
identifier that attained each finite minimum. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def stateThresholdOffers {n k : ℕ} (block : Fin n → Fin k)
    (threshold : Fin n → WithTop ℝ) : List (Fin n) →List (WitnessSeedOffer k (Fin n))
  | [] =>[]
  | v::rest =>(if threshold v≠⊤ then [(block v,(threshold v).untopD 0,v)] else [])++
      stateThresholdOffers block threshold rest

noncomputable def buildStateThresholdOffers {n k : ℕ} (block : Fin n → Fin k)
    (threshold : Fin n → WithTop ℝ) : List (Fin n) →Comp (List (WitnessSeedOffer k (Fin n)))
  | [] =>Comp.pure []
  | v::rest =>
    Comp.bind (Comp.emit .arrayRead (threshold v)) fun value =>
    Comp.bind (Comp.emit .wordCmp (decide (value≠⊤))) fun finite =>
    Comp.bind (Comp.emit .branch finite) fun active =>
      if active then
        Comp.bind (Comp.emit .realCopy (value.untopD 0)) fun copied =>
        Comp.bind (Comp.emit .arrayRead (block v)) fun target =>
        Comp.bind (Comp.emitN .arrayWrite 3 (target,copied,v)) fun record =>
        Comp.bind (buildStateThresholdOffers block threshold rest) fun tail =>
          Comp.emit .arrayWrite (record::tail)
      else buildStateThresholdOffers block threshold rest

@[simp] theorem buildStateThresholdOffers_val {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) (states : List (Fin n)) :
    (buildStateThresholdOffers block threshold states).val=stateThresholdOffers block threshold states := by
  induction states with
  | nil =>rfl
  | cons v rest ih =>
    simp only [buildStateThresholdOffers,stateThresholdOffers,Comp.bind_val',Comp.emit_val]
    by_cases h : threshold v≠⊤ <;> simp [h,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih]

theorem buildStateThresholdOffers_cost {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) (states : List (Fin n)) :
    (buildStateThresholdOffers block threshold states).cost ≤ 9*states.length := by
  induction states with
  | nil =>rfl
  | cons v rest ih =>
    simp only [buildStateThresholdOffers,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    by_cases h : threshold v≠⊤ <;> simp [h,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,
      Comp.emitN_val,List.length_cons] <;> omega

theorem stateThresholdOffers_length {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) (states : List (Fin n)) :
    (stateThresholdOffers block threshold states).length ≤ states.length := by
  induction states with
  | nil =>rfl
  | cons v rest ih =>
    simp only [stateThresholdOffers,List.length_append]
    split_ifs <;> simp only [List.length_singleton,List.length_nil,List.length_cons] <;> omega

theorem stateThresholdOffers_mem {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) (states : List (Fin n)) (B : Fin k) (w : ℝ) (id : Fin n) :
    (B,w,id)∈stateThresholdOffers block threshold states ↔
      id∈states ∧block id=B ∧threshold id=(w : WithTop ℝ) := by
  induction states with
  | nil =>simp [stateThresholdOffers]
  | cons v rest ih =>
    simp only [stateThresholdOffers,List.mem_append,ih,List.mem_cons]
    cases hv : threshold v with
    | top =>simp only [hv,ne_eq,not_true_eq_false,if_false,List.not_mem_nil,false_or];aesop
    | coe value =>
      simp only [hv,WithTop.coe_ne_top,ne_eq,not_false_eq_true,if_true,WithTop.untopD_coe,
        List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      aesop

noncomputable def buildStateArgminTable {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) : Comp (Fin k →WitnessedMinimum (Fin n)) :=
  Comp.bind (buildStateThresholdOffers block threshold (List.finRange n)) reduceWitnessSeedOffers

theorem buildStateArgminTable_cost {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) :
    (buildStateArgminTable block threshold).cost ≤ k+26*n+1 := by
  have ho:=buildStateThresholdOffers_cost block threshold (List.finRange n)
  have hr:=reduceWitnessSeedOffers_cost (buildStateThresholdOffers block threshold (List.finRange n)).val
  have hl:=stateThresholdOffers_length block threshold (List.finRange n)
  simp only [List.length_finRange] at ho hl
  rw [buildStateThresholdOffers_val] at hr
  simp only [buildStateArgminTable,Comp.bind_cost',buildStateThresholdOffers_val]
  omega

theorem buildStateArgminTable_origin {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) (B : Fin k) (w : ℝ) (id : Fin n)
    (h : (buildStateArgminTable block threshold).val B=some (w,id)) :
    block id=B ∧threshold id=(w : WithTop ℝ) := by
  have hm:=reduceWitnessSeedOffers_origin
    (buildStateThresholdOffers block threshold (List.finRange n)).val B w id h
  rw [buildStateThresholdOffers_val,stateThresholdOffers_mem] at hm
  exact hm.2

end SSSP.Outer
