import SSSP.Model.CostModel
import Mathlib.Data.Fintype.Basic
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

variable {n : ℕ}
def minimumDepth (depth : Fin n → ℕ) : List (Fin n) → Option (Fin n)
 | [] => none
 | v::vs => match minimumDepth depth vs with
   | none => some v
   | some old => some (if depth v < depth old then v else old)

noncomputable def insertDepthMinimum (key : Fin n → Fin n) (depth : Fin n → ℕ)
 (v : Fin n) (cache : Fin n → Option (Fin n)) : Comp (Fin n → Option (Fin n)) :=
 Comp.bind (Comp.emit .arrayRead (key v)) fun c =>
 Comp.bind (Comp.emit .arrayRead (cache c)) fun previous =>
 match previous with
 | none => Comp.emit .arrayWrite (Function.update cache c (some v))
 | some old =>
   Comp.bind (Comp.emitN .arrayRead 2 (depth v,depth old)) fun values =>
   Comp.bind (Comp.emit .wordCmp (decide (values.1<values.2))) fun smaller =>
   Comp.bind (Comp.emit .branch smaller) fun smaller =>
   Comp.emit .arrayWrite (Function.update cache c (some (if smaller then v else old)))

noncomputable def buildDepthMinima (key : Fin n → Fin n) (depth : Fin n → ℕ) :
 List (Fin n) → Comp (Fin n → Option (Fin n))
 | [] => Comp.emitN .arrayWrite n (fun _=>none)
 | v::vs => Comp.bind (buildDepthMinima key depth vs) (insertDepthMinimum key depth v)

theorem insertDepthMinimum_cost (key : Fin n → Fin n) (depth : Fin n → ℕ)
 (v : Fin n) (cache : Fin n → Option (Fin n)) :
 (insertDepthMinimum key depth v cache).cost ≤ 7 := by
 cases h : cache (key v) <;>
 simp [insertDepthMinimum,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,Comp.emit_val,h]

theorem buildDepthMinima_cost (key : Fin n → Fin n) (depth : Fin n → ℕ)
 (vs : List (Fin n)) : (buildDepthMinima key depth vs).cost ≤ n+7*vs.length := by
 induction vs with
 | nil => simp [buildDepthMinima]
 | cons v vs ih =>
   have hs := insertDepthMinimum_cost key depth v (buildDepthMinima key depth vs).val
   simp only [buildDepthMinima,Comp.bind_cost',List.length_cons]
   omega

theorem buildDepthMinima_val (key : Fin n → Fin n) (depth : Fin n → ℕ)
 (vs : List (Fin n)) (c : Fin n) :
 (buildDepthMinima key depth vs).val c=minimumDepth depth (vs.filter (fun v=>decide (key v=c))) := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
   simp only [buildDepthMinima,Comp.bind_val',insertDepthMinimum,Comp.emit_val]
   by_cases he : c=key v
   · subst c
     simp only [List.filter_cons,decide_true,↓reduceIte,minimumDepth]
     rw [← ih]
     cases h : (buildDepthMinima key depth vs).val (key v) with
     | none => simp [h,Comp.bind_val',Comp.emit_val,Function.update_self]
     | some old =>
       simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val,Function.update_self,Option.some.injEq]
       by_cases hlt : depth v < depth old <;> simp [hlt]
   · have hn : key v≠c := Ne.symm he
     simp only [List.filter_cons,hn,decide_false,Bool.false_eq_true,↓reduceIte]
     cases h : (buildDepthMinima key depth vs).val (key v) <;>
       simp [h,Comp.bind_val',Comp.emit_val,Comp.emitN_val,Function.update_of_ne he,ih]

theorem minimumDepth_none (depth : Fin n → ℕ) (vs : List (Fin n)) :
 minimumDepth depth vs=none ↔ vs=[] := by
 cases vs with
 | nil => simp [minimumDepth]
 | cons v vs => cases h : minimumDepth depth vs <;> simp [minimumDepth,h]

theorem minimumDepth_spec (depth : Fin n → ℕ) (vs : List (Fin n)) (v : Fin n)
 (hv : minimumDepth depth vs=some v) : v∈vs ∧∀w∈vs,depth v≤depth w := by
 induction vs generalizing v with
 | nil => simp [minimumDepth] at hv
 | cons x xs ih =>
   simp only [minimumDepth] at hv
   cases hs : minimumDepth depth xs with
   | none =>
     rw [hs] at hv
     have he : x=v := Option.some.inj hv
     have hx : xs=[] := (minimumDepth_none depth xs).mp hs
     subst v; subst xs; simp
   | some old =>
     rw [hs] at hv
     have hi := ih old hs
     by_cases h : depth x<depth old
     · simp only [h,↓reduceIte,Option.some.injEq] at hv
       subst v
       refine ⟨List.mem_cons_self,?_⟩
       intro w hw
       rcases List.mem_cons.mp hw with rfl | hw
       · exact le_rfl
       · exact (le_of_lt h).trans (hi.2 w hw)
     · simp only [h,↓reduceIte,Option.some.injEq] at hv
       subst v
       refine ⟨List.mem_cons_of_mem _ hi.1,?_⟩
       intro w hw
       rcases List.mem_cons.mp hw with rfl | hw
       · omega
       · exact hi.2 w hw

end SSSP.Primitives
