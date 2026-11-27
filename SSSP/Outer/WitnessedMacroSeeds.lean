import SSSP.Outer.WitnessedSeedReduction
import SSSP.Outer.MacroSeedConstruction

/-! Actual macro seed construction retaining original physical edge IDs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

def witnessMacroOffers {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ) :
    List (Fin m) → List (WitnessSeedOffer k (Fin m))
  | [] =>[]
  | e::rest =>(if isMacro e then [(block (u e),weight e,e),(block (v e),weight e,e)] else [])++
      witnessMacroOffers isMacro u v block weight rest

noncomputable def buildWitnessMacroOffers {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ) :
    List (Fin m) → Comp (List (WitnessSeedOffer k (Fin m)))
  | [] =>Comp.pure []
  | e::rest =>
    Comp.bind (Comp.emit .arrayRead (isMacro e)) fun macroFlag =>
    Comp.bind (Comp.emit .branch macroFlag) fun active =>
      if active then
        Comp.bind (Comp.emit .arrayRead (u e)) fun x =>
        Comp.bind (Comp.emit .arrayRead (v e)) fun y =>
        Comp.bind (Comp.emit .arrayRead (weight e)) fun value =>
        Comp.bind (Comp.emit .arrayRead (block x)) fun bx =>
        Comp.bind (Comp.emit .arrayRead (block y)) fun by0 =>
        Comp.bind (Comp.emitN .arrayWrite 6 ((bx,value,e),(by0,value,e))) fun records =>
        Comp.bind (buildWitnessMacroOffers isMacro u v block weight rest) fun tail =>
          Comp.emitN .arrayWrite 2 (records.1::records.2::tail)
      else buildWitnessMacroOffers isMacro u v block weight rest

@[simp] theorem buildWitnessMacroOffers_val {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ)
    (edges : List (Fin m)) :
    (buildWitnessMacroOffers isMacro u v block weight edges).val=
      witnessMacroOffers isMacro u v block weight edges := by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    simp only [buildWitnessMacroOffers,witnessMacroOffers,Comp.bind_val',Comp.emit_val]
    cases isMacro e <;> simp [Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih]

theorem buildWitnessMacroOffers_cost {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ)
    (edges : List (Fin m)) :
    (buildWitnessMacroOffers isMacro u v block weight edges).cost ≤ 15*edges.length := by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    simp only [buildWitnessMacroOffers,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases isMacro e <;> simp only [Bool.false_eq_true,if_false,if_true,Comp.bind_cost',
      Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,Comp.emitN_val,List.length_cons] <;> omega

@[simp] theorem witnessMacroOffers_forget {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ)
    (edges : List (Fin m)) :
    (witnessMacroOffers isMacro u v block weight edges).map forgetSeedOffer=
      macroEndpointOffers isMacro u v block weight edges := by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    simp only [witnessMacroOffers,macroEndpointOffers,List.map_append,ih]
    cases isMacro e <;> rfl

theorem witnessMacroOffers_length {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ)
    (edges : List (Fin m)) :
    (witnessMacroOffers isMacro u v block weight edges).length ≤ 2*edges.length := by
  have h:=macroEndpointOffers_length isMacro u v block weight edges
  rw [←witnessMacroOffers_forget] at h
  simpa only [List.length_map] using h

theorem witnessMacroOffers_mem {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ)
    (edges : List (Fin m)) (B : Fin k) (w : ℝ) (id : Fin m) :
    (B,w,id)∈witnessMacroOffers isMacro u v block weight edges ↔
      id∈edges ∧isMacro id=true ∧weight id=w ∧(block (u id)=B ∨block (v id)=B) := by
  induction edges with
  | nil =>simp [witnessMacroOffers]
  | cons e rest ih =>
    simp only [witnessMacroOffers,List.mem_append,ih,List.mem_cons]
    by_cases h : isMacro e=true
    · simp only [h,if_true,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      aesop
    · simp only [h,if_false,List.not_mem_nil,false_or]
      aesop

noncomputable def buildWitnessMacroSeeds {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ) :
    Comp (Fin k → WitnessedMinimum (Fin m)) :=
  Comp.bind (buildWitnessMacroOffers isMacro u v block weight (List.finRange m)) reduceWitnessSeedOffers

@[simp] theorem buildWitnessMacroSeeds_value {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ) :
    witnessTableValue (buildWitnessMacroSeeds isMacro u v block weight).val=
      (buildMacroSeeds isMacro u v block weight).val := by
  simp only [buildWitnessMacroSeeds,buildMacroSeeds,Comp.bind_val',reduceWitnessSeedOffers_value,
    buildWitnessMacroOffers_val,witnessMacroOffers_forget,buildMacroEndpointOffers_val]

theorem buildWitnessMacroSeeds_cost {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ) :
    (buildWitnessMacroSeeds isMacro u v block weight).cost ≤ k+49*m+1 := by
  have ho:=buildWitnessMacroOffers_cost isMacro u v block weight (List.finRange m)
  have hr:=reduceWitnessSeedOffers_cost (buildWitnessMacroOffers isMacro u v block weight (List.finRange m)).val
  have hl:=witnessMacroOffers_length isMacro u v block weight (List.finRange m)
  simp only [List.length_finRange] at ho hl
  rw [buildWitnessMacroOffers_val] at hr
  simp only [buildWitnessMacroSeeds,Comp.bind_cost',buildWitnessMacroOffers_val]
  omega

theorem buildWitnessMacroSeeds_origin {m n k : ℕ} (isMacro : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (weight : Fin m → ℝ)
    (B : Fin k) (w : ℝ) (id : Fin m)
    (h : (buildWitnessMacroSeeds isMacro u v block weight).val B=some (w,id)) :
    isMacro id=true ∧weight id=w ∧(block (u id)=B ∨block (v id)=B) := by
  have hm:=reduceWitnessSeedOffers_origin
    (buildWitnessMacroOffers isMacro u v block weight (List.finRange m)).val B w id h
  rw [buildWitnessMacroOffers_val,witnessMacroOffers_mem] at hm
  exact hm.2

end SSSP.Outer
